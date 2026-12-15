import PyLean.TextLibs.ReApi
import PyLean.CoreLibs.Functools.Lru

/-!
The module level of `Lib/re/__init__.py`, CPython 3.15.2: `_compile` with its two caches, the public
functions that forward to it (`prefixmatch`, `fullmatch`, `search`, `sub`, `subn`, `split`, `findall`,
`finditer`, `compile`), `purge`, `escape`, `_compile_template` and `_pickle`.

Scope. The SRE engine (`Modules/_sre`) is not part of these rows: the `Pattern` method a function
forwards to is a fallible callback `call` that receives the pattern object, the method name and the
exact arguments (for `sub` and `subn` it may also change the module state), and `_compiler.compile`
is a fallible callback `Env.cc` (its own model is `compilePat`).
Objects are modelled by identity: a compiled pattern carries an `id`, fresh for every successful
compile. `str` and `bytes` subclasses that override `__eq__` or `__hash__` are out of scope: a pattern
is equal to another of the same class with the same characters. The arguments of the public functions
are bound as `Python/ceval.c:1738-1984` (`initialize_locals`) binds them; the "Did you mean" suggestion
of an unknown keyword (`_Py_CalculateSuggestions`) is not rendered, so that message starts with `~`.
-/

namespace PyLean.TextLibs.Re.Mod

open PyLean PyLean.TextLibs.Re PyLean.CoreLibs.Functools

/-! ### Objects -/

/-- A compiled pattern object: its identity and its contents. -/
structure PObj where
  id : Nat
  pat : Pat
  deriving Repr, Inhabited

/-- A `flags` argument that is not an `int` (nor a `RegexFlag`): its identity, its class, `hash(flags)`
(the value, or the exception its `__hash__` raises), its truth value (`__bool__` may raise) and
`flags & DEBUG` (which may raise). How it compares equal to another flags value is the callback
`Env.feq`. -/
structure FObj where
  id : Nat
  cls : String
  hash : Py Int
  truth : Py Bool
  band : Py Bool
  deriving Repr, DecidableEq

/-- The `flags` argument: an `int` (including `bool` and the `_zero_sentinel`), a `RegexFlag` member
(its `.value`), or another object. -/
inductive FArg where
  | int (v : Int)
  | rflag (v : Int)
  | obj (o : FObj)
  deriving Repr, DecidableEq

/-- `flags` after `if isinstance(flags, RegexFlag): flags = flags.value`. -/
inductive FV where
  | int (v : Int)
  | obj (o : FObj)
  deriving Repr, DecidableEq

/-- The `pattern` argument: an instance of `str` or `bytes` (`cls` is its class, `str`, `bytes` or a
subclass), a compiled pattern, or another object (its class and the exception its `__hash__` raises,
if any). -/
inductive MArg where
  | str (cls : String) (s : List Nat)
  | bytes (cls : String) (s : List Nat)
  | pat (o : PObj)
  | obj (cls : String) (hashErr : Option PyExc)
  deriving Repr, Inhabited

/-- What `_compiler.compile(pattern, flags)` is given. -/
structure Src where
  cls : String
  isbytes : Bool
  s : List Nat
  deriving Repr, DecidableEq

/-- A key of `_cache` and `_cache2`, the tuple `(type(pattern), pattern, flags)`: only a `str` or
`bytes` pattern is ever stored, so the key is its class, its kind, its characters and the flags
object itself. -/
structure KObj where
  cls : String
  isbytes : Bool
  s : List Nat
  f : FV
  deriving Repr, DecidableEq

/-- An entry of a cache dict (`PyDictKeyEntry`): the key, the hash stored with it (`me_hash`) and the
value. -/
abbrev Ent := KObj × Int × PObj

/-- A slot of `dk_indices` (`dictkeys_get_index`, `Objects/dictobject.c:517-539`): `DKIX_EMPTY`,
`DKIX_DUMMY` (the slot of a deleted entry) or the index of an entry of `dk_entries`. -/
inductive Ix where
  | empty
  | dummy
  | ent (ix : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A cache dict, as `Objects/dictobject.c` lays it out: `dk_log2_size` (`0` only for `Py_EMPTY_KEYS`,
the table of `{}` and of a cleared dict, `:636-651`), `dk_indices` (`2 ** dk_log2_size` slots),
`dk_entries[0 .. dk_nentries)` (`none` is an entry whose key and value `delitem_common` set to NULL,
`:2883-2924`) and `dk_usable`. Every key is a tuple, so an allocated table is `DICT_KEYS_GENERAL`
(`insert_to_emptydict` picks it for a non-`str` key, `:2054-2097`, and `dictresize` keeps it,
`:2156-2304`). `ma_used` is the number of entries that are not deleted (`Tab.used`); dict order is
the order of `dk_entries` (`Tab.live`). -/
structure Tab where
  log2 : Nat
  idx : List Ix
  ents : List (Option Ent)
  usable : Nat
  deriving Repr, Inhabited

/-- `Py_EMPTY_KEYS`, `Objects/dictobject.c:636-653`: `dk_log2_size` 0, so mask 0 and one reachable
`DKIX_EMPTY` slot, no entries, `dk_usable` 0. -/
def Tab.emptyKeys : Tab := ⟨0, [.empty], [], 0⟩

/-- What `_compile` calls that is not part of its body: `_compiler.compile` (`cc`); `stored == new` for
two flags values that are not the same object and not both `int` (`feq`: `PyObject_RichCompare` and
the truth of its result, `Objects/object.c:1122-1148`; Python code, fallible: the `__eq__` of the flags
object, reflected when the stored one is an `int`); the hash of the key tuple from the hash of its
flags (`thash`: `tuple_hash`, `Objects/tupleobject.c:372-414`, over the hashes of `type(pattern)` and of
`pattern`, which cannot fail for a `str` or `bytes`, and of `flags`); `hash()` of an `int` (`ihash`);
`except KeyError` (`isKE`: the exception is a `KeyError` or of a subclass); and
`except (StopIteration, RuntimeError, KeyError)` around an eviction (`delCatch`). -/
structure Env where
  cc : Src → FV → Py Pat
  feq : FV → FV → Py Bool
  thash : Src → Int → Int
  ihash : Int → Int
  isKE : PyExc → Bool
  delCatch : PyExc → Bool

/-- A key of `_compile_template`'s `lru_cache`: the pattern compares as `pattern_richcompare`,
`Modules/_sre/sre.c:3113-3160`, does (flags, kind, code, pattern), and the replacement as a `str` or
`bytes` value; `unhashable` is a replacement whose `__hash__` raises `TypeError`. -/
inductive RKey where
  | str (s : List Nat)
  | bytes (s : List Nat)
  | unhashable (cls : String)
  | obj (cls : String)
  deriving Repr, DecidableEq

/-- The pattern part of a template key: what `pattern_richcompare` compares. -/
structure PKey where
  flags : Nat
  isbytes : Int
  code : List Nat
  pattern : Option (List Nat)
  deriving Repr, DecidableEq

abbrev TKey := PKey × RKey

/-- A template object made by `_sre.template`: its identity and the list it was made from. -/
structure TObj where
  id : Nat
  items : List TItem
  deriving Repr, DecidableEq, Inhabited

/-- The module state: `_cache` (LRU) and `_cache2` (FIFO) as hash tables, the state of
`_compile_template`'s `lru_cache`, the module globals `_MAXCACHE` and `_MAXCACHE2` (read at every
call), and the next identities of a new pattern and a new template. -/
structure St where
  c1 : Tab
  c2 : Tab
  tpl : CLru TKey TObj
  max1 : Nat
  max2 : Nat
  next : Nat
  tnext : Nat

/-- The state at import: empty caches, `_MAXCACHE = 512`, `_MAXCACHE2 = 256`,
`Lib/re/__init__.py:328-329`. -/
def St.init (next tnext : Nat) : St := ⟨.emptyKeys, .emptyKeys, emptyC, 512, 256, next, tnext⟩

/-! ### `_compile`, `Lib/re/__init__.py:332-374`

The two caches are dicts whose keys are tuples. A dict operation hashes the key (`_PyObject_HashFast`;
a failure that is exactly a `TypeError` becomes `cannot use 'tuple' as a dict key (...)`,
`dict_unhashable_type`, `Objects/dictobject.c:2441-2460`) and looks it up (`_Py_dict_lookup`,
`:1328-1391`, with `compare_generic`, `:1182-1207`): an entry matches when it is the key itself, or
when its stored hash equals the key's and `stored == key` is true; that comparison is Python code and
its exception propagates. The key tuple is built afresh at every call, so it is never a stored key.

Each cache is modelled as the hash table itself (`Tab`): the order in which a lookup compares the
entries of one hash is the order of their slots on the probe sequence, which is not insertion order
once a deletion has left a `DKIX_DUMMY` that a later insertion reuses (`find_empty_slot`), until a
resize rebuilds the slots in dict order. Comparisons are values here, so how many times a flags
object's `__eq__` or `__hash__` runs is not modelled, nor one that changes `_cache` or `_cache2`
(CPython then restarts the lookup, `DKIX_KEY_CHANGED`). -/

/-- `if isinstance(flags, RegexFlag): flags = flags.value`, `:334-335`. -/
def flagsValue : FArg → FV
  | .int v => .int v
  | .rflag v => .int v
  | .obj o => .obj o

/-- `hash(flags)`. -/
def fhashV (E : Env) : FV → Py Int
  | .int v => .ok (E.ihash v)
  | .obj o => o.hash

/-- The exception `hash(pattern)` raises. -/
def phash : MArg → Option PyExc
  | .obj _ e => e
  | _ => none

/-- `dict_unhashable_type`, `Objects/dictobject.c:2441-2460`: a failed hash of a dict key that is
exactly a `TypeError` is re-raised as `cannot use 'tuple' as a dict key (...)`; anything else as it
is. -/
def dictErr : PyExc → PyExc
  | .typeError m => .typeError s!"cannot use 'tuple' as a dict key ({m})"
  | e => e

/-- `hash((type(pattern), pattern, flags))`, item by item (`tuple_hash`,
`Objects/tupleobject.c:372-414`): the exception an item's hash raises, or the key and its hash (`none`
for a pattern that is not a `str` or `bytes`: no cache holds a key of its type, so no entry compares
equal to it, and the first items of the tuples differ before any Python code runs). -/
def keyHash (E : Env) (pattern : MArg) (f : FV) : Py (Option (KObj × Int)) :=
  match phash pattern with
  | some e => .error e
  | none =>
    match fhashV E f with
    | .error e => .error e
    | .ok fh =>
      .ok (match pattern with
        | .str c s => some (⟨c, false, s, f⟩, E.thash ⟨c, false, s⟩ fh)
        | .bytes c s => some (⟨c, true, s, f⟩, E.thash ⟨c, true, s⟩ fh)
        | _ => none)

/-- `PyObject_RichCompareBool(stored, new, Py_EQ)` on the flags items, `Objects/object.c:1122-1148`:
the same object is equal; two `int`s compare by value (no Python code); anything else is `feq`. -/
def flagsEq (E : Env) : FV → FV → Py Bool
  | .int a, .int b => .ok (decide (a = b))
  | .obj a, .obj b => if a.id = b.id then .ok true else E.feq (.obj a) (.obj b)
  | a, b => E.feq a b

/-- `stored == key` for two key tuples, `tuple_richcompare`, `Objects/tupleobject.c:738-788`: item by
item with `PyObject_RichCompareBool`, stopping at the first item that differs. The types compare by
identity (classes by identity); two patterns of the same class compare as `str` or `bytes` do (no
Python code: subclasses that override `__eq__` are out of scope); then the flags (`flagsEq`). -/
def keyEq (E : Env) (sk k : KObj) : Py Bool :=
  if sk.cls ≠ k.cls then .ok false
  else if sk.isbytes ≠ k.isbytes ∨ sk.s ≠ k.s then .ok false
  else flagsEq E sk.f k.f

/-! #### The hash table, `Objects/dictobject.c` -/

namespace Tab

/-- `DK_MASK(dk)`. -/
def mask (t : Tab) : Nat := 2 ^ t.log2 - 1

/-- `dictkeys_get_index(dk, i)`, `:517-539`. -/
def slot (t : Tab) (i : Nat) : Ix := t.idx.getD i .empty

/-- `DK_ENTRIES(dk)[ix]`, `none` once deleted. -/
def entry (t : Tab) (ix : Nat) : Option Ent := t.ents.getD ix none

/-- The entries in dict order: the order of `dk_entries`, deleted ones skipped. -/
def live (t : Tab) : List Ent := t.ents.filterMap id

/-- `ma_used`. -/
def used (t : Tab) : Nat := t.live.length

/-- The bound on the probe loops (model fuel, never a Python outcome): the probe sequence reaches every
slot within `2 ** dk_log2_size + 13` steps (`perturb` is 0 after 13 shifts of 5 bits, then
`i -> 5*i + 1` runs through every slot, `:360-366`), and a table always keeps an empty slot
(`dk_usable` stays below the size). -/
def fuel (t : Tab) : Nat := 2 ^ t.log2 + 64

end Tab

/-- `(size_t)hash`. -/
def u64 (h : Int) : Nat := (h % (2 ^ 64 : Int)).toNat

/-- One step of every probe loop (`do_lookup`, `lookdict_index`, `find_empty_slot`,
`build_indices_generic`): `perturb >>= PERTURB_SHIFT; i = mask & (i*5 + perturb + 1)`, with
`PERTURB_SHIFT` 5 (`:329`). A wrap of the C sum modulo `2**64` is invisible to `& mask`, since the
size divides `2**64`. -/
def pstep (mask i perturb : Nat) : Nat × Nat :=
  ((i * 5 + (perturb >>> 5) + 1) &&& mask, perturb >>> 5)

/-- The `n`-th slot of the probe sequence of the `size_t` hash `u`: `u & mask`, then the recurrence of
`pstep` with `perturb` shifted right `5 * n` bits. -/
def ppos (mask u : Nat) : Nat → Nat
  | 0 => u &&& mask
  | n + 1 => (ppos mask u n * 5 + (u >>> (5 * (n + 1))) + 1) &&& mask

/-- The slots of the probe sequence of `u` within the bound, in probe order. -/
def probeSlots (t : Tab) (u : Nat) : List Ix :=
  (List.range t.fuel).map fun j => t.slot (ppos t.mask u j)

/-- The probe loop of `do_lookup`, `:1081-1123` (unrolled twice in C, the same loop): stop at
`DKIX_EMPTY` (not found), pass a `DKIX_DUMMY`, and run `check_lookup` (`cmp`) on an entry: its
exception, a match, or go on. -/
def probeLook (t : Tab) (cmp : Nat → Py Bool) : Nat → Nat → Nat → Py (Option Nat)
  | 0, _, _ => .error .modelFuel
  | n + 1, i, p =>
    match t.slot i with
    | .empty => .ok none
    | .dummy => probeLook t cmp n (pstep t.mask i p).1 (pstep t.mask i p).2
    | .ent ix =>
      match cmp ix with
      | .error e => .error e
      | .ok true => .ok (some ix)
      | .ok false => probeLook t cmp n (pstep t.mask i p).1 (pstep t.mask i p).2

/-- The probe loop of `find_empty_slot` (`:1845-1859`; `stop` is the negation of `is_unusable_slot`,
`:1832-1840`, which in the default build holds only for an entry, so a `DKIX_DUMMY` slot is reused),
of `build_indices_generic` (`:2100-2113`, `stop` is `DKIX_EMPTY`) and of `lookdict_index`: the first
slot that stops it. -/
def findSlot (t : Tab) (stop : Ix → Bool) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, i, p =>
    if stop (t.slot i) then some i
    else findSlot t stop n (pstep t.mask i p).1 (pstep t.mask i p).2

/-- `is_unusable_slot(ix)`, `:1832-1840`, default build: `ix >= 0`. -/
def unusable : Ix → Bool
  | .ent _ => true
  | _ => false

/-- `lookdict_index(dk, hash, index)`, `:1060-1079`: the slot holding entry `ix` on the probe sequence
of `h`; `DKIX_EMPTY` (`none`) at an empty slot. -/
def indexSlot (t : Tab) (h : Int) (ix : Nat) : Option Nat :=
  match findSlot t (fun s => s == .ent ix || s == .empty) t.fuel (u64 h &&& t.mask) (u64 h) with
  | some i => if t.slot i = .ent ix then some i else none
  | none => none

/-- `compare_generic(mp, dk, ep0, ix, key, hash)`, `:1181-1207`, for a key tuple built afresh (never
`ep->me_key` itself): an entry whose `me_hash` is `h` runs `stored == key` (`keyEq`, Python code); any
other entry does not match. An index slot never names a deleted entry. -/
def cmpGeneric (E : Env) (t : Tab) (k : KObj) (h : Int) (ix : Nat) : Py Bool :=
  match t.entry ix with
  | none => .ok false
  | some (sk, eh, _) => if eh = h then keyEq E sk k else .ok false

/-- `_Py_dict_lookup(mp, key, hash)`, `:1322-1391`: the probe loop from `hash & mask` with
`perturb = hash`. On `Py_EMPTY_KEYS` (a `DICT_KEYS_UNICODE` table, so `unicodekeys_lookup_generic`)
the one slot is empty and nothing is compared. A comparison that changes the dict (`DKIX_KEY_CHANGED`,
a restart) is out of scope: comparisons are values here. -/
def lookD (E : Env) (k : KObj) (h : Int) (t : Tab) : Py (Option Nat) :=
  probeLook t (cmpGeneric E t k h) t.fuel (u64 h &&& t.mask) (u64 h)

/-- `USABLE_FRACTION(n)`, `:581`. -/
def usableFraction (n : Nat) : Nat := (n <<< 1) / 3

/-- `calculate_log2_keysize(minsize)`, `:584-604` (the 64-bit `_Py_bit_length` branch), with
`PyDict_MINSIZE` 8 (`:116`). -/
def calcLog2 (minsize : Nat) : Nat := bitLength (max minsize 8 - 1)

/-- `new_keys_object(log2_size, 0)`, `:793-847`: every slot `DKIX_EMPTY`, no entries,
`dk_usable = USABLE_FRACTION(size)`. -/
def newTab (log2 : Nat) : Tab :=
  ⟨log2, List.replicate (2 ^ log2) .empty, [], usableFraction (2 ^ log2)⟩

/-- `build_indices_generic(keys, ep, n)`, `:2100-2113`: entry `ix`, in order, goes to the first
`DKIX_EMPTY` slot of its hash's probe sequence. -/
def buildIdx (t : Tab) : List Ent → Nat → Py Tab
  | [], _ => .ok t
  | e :: rest, ix =>
    match findSlot t (· == .empty) t.fuel (u64 e.2.1 &&& t.mask) (u64 e.2.1) with
    | none => .error .modelFuel
    | some i => buildIdx { t with idx := t.idx.set i (.ent ix) } rest (ix + 1)

/-- `dictresize(mp, log2_newsize, 0)`, `:2155-2305`, generic to generic: `MemoryError` for a size of
`2**64` or more; otherwise a new table holding the live entries in dict order (no `DKIX_DUMMY` left),
its slots rebuilt by `build_indices_generic`, and `dk_usable` reduced by `ma_used`. -/
def resize (t : Tab) (log2new : Nat) : Py Tab :=
  if log2new ≥ 64 then .error (.named "MemoryError" "")
  else
    match buildIdx (newTab log2new) t.live 0 with
    | .error e => .error e
    | .ok n => .ok { n with ents := t.live.map some, usable := usableFraction (2 ^ log2new) - t.used }

/-- `insert_combined_dict(mp, hash, key, value)`, `:1867-1909`, on a generic table: when `dk_usable` is
0, `insertion_resize` (`:1861-1865`) to `calculate_log2_keysize(GROWTH_RATE(mp))`, `GROWTH_RATE` being
`ma_used*3` (`:628`); then the entry is appended and its index stored in the first slot of the probe
sequence that is `DKIX_EMPTY` or `DKIX_DUMMY` (`find_empty_slot`). -/
def insertCombined (t : Tab) (e : Ent) : Py Tab :=
  match (if t.usable = 0 then resize t (calcLog2 (t.used * 3)) else .ok t) with
  | .error x => .error x
  | .ok t =>
    match findSlot t (fun s => !unusable s) t.fuel (u64 e.2.1 &&& t.mask) (u64 e.2.1) with
    | none => .error .modelFuel
    | some i => .ok { t with idx := t.idx.set i (.ent t.ents.length), ents := t.ents ++ [some e],
                             usable := t.usable - 1 }

/-- `insert_to_emptydict(mp, key, hash, value)`, `:2053-2095`, for a tuple key: a generic table of
`PyDict_LOG_MINSIZE` 3 (`:115`), the entry at index 0 in slot `hash & 7`, `dk_usable` 5 - 1. -/
def insertEmpty (e : Ent) : Tab :=
  let n := newTab 3
  { n with idx := n.idx.set (u64 e.2.1 &&& 7) (.ent 0), ents := [some e], usable := n.usable - 1 }

/-- `delitem_common(mp, hash, ix, old_value)`, `:2882-2923`, combined table: the slot `lookdict_index`
finds becomes `DKIX_DUMMY`, and the entry's key and value NULL (`ma_used` drops by one). `hashpos` is
never `DKIX_EMPTY` there (an assert); that case is model fuel. -/
def delItem (t : Tab) (h : Int) (ix : Nat) : Py Tab :=
  match indexSlot t h ix with
  | none => .error .modelFuel
  | some i => .ok { t with idx := t.idx.set i .dummy, ents := t.ents.set ix none }

/-! #### The dict operations `_compile` runs -/

/-- `d[key]` (`_PyDict_Subscript`, `:3785-3794`, and `_PyDict_SubscriptKnownHash`, `:3755-3783`):
hash, then look up; `none` is the `KeyError` of a missing key. -/
def getD (E : Env) (kh : Py (Option (KObj × Int))) (t : Tab) : Py (Option PObj) :=
  match kh with
  | .error e => .error (dictErr e)
  | .ok none => .ok none
  | .ok (some (k, h)) =>
    match lookD E k h t with
    | .error e => .error e
    | .ok none => .ok none
    | .ok (some ix) => .ok ((t.entry ix).map (·.2.2))

/-- `d.pop(key, None)` (`dict_pop_default`, `:3342-3354`, `pop_lock_held`, `:3277-3311`, and
`_PyDict_Pop_KnownHash`, `:3233-3275`): a dict with `ma_used == 0` gives the default without hashing;
otherwise hash, look up, and delete the entry found (`delitem_common`). -/
def popD (E : Env) (kh : Py (Option (KObj × Int))) (t : Tab) : Py (Option PObj × Tab) :=
  if t.used = 0 then .ok (none, t)
  else
    match kh with
    | .error e => .error (dictErr e)
    | .ok none => .ok (none, t)
    | .ok (some (k, h)) =>
      match lookD E k h t with
      | .error e => .error e
      | .ok none => .ok (none, t)
      | .ok (some ix) =>
        match delItem t h ix with
        | .error e => .error e
        | .ok t' => .ok ((t.entry ix).map (·.2.2), t')

/-- `d[key] = p` (`setitem_take2_lock_held`, `:2748-2760`, and `setitem_take2_lock_held_known_hash`,
`:2733-2746`): hash; `Py_EMPTY_KEYS` goes to `insert_to_emptydict`; otherwise `insertdict`
(`:2000-2049`): look up; an entry found keeps its key and stored hash and gets the new value
(`replace_value`), otherwise `insert_combined_dict`. -/
def setD (E : Env) (kh : Py (Option (KObj × Int))) (p : PObj) (t : Tab) : Py Tab :=
  match kh with
  | .error e => .error (dictErr e)
  | .ok none => .ok t
  | .ok (some (k, h)) =>
    if t.log2 = 0 then .ok (insertEmpty (k, h, p))
    else
      match lookD E k h t with
      | .error e => .error e
      | .ok (some ix) => .ok { t with ents := t.ents.modify ix (Option.map fun q => (q.1, q.2.1, p)) }
      | .ok none => insertCombined t (k, h, p)

/-- `next(iter(d))` (`dictiter_iternextkey_lock_held`, `:5670-5735`): the first entry of `dk_entries`
that is not deleted. -/
def firstLive (t : Tab) : Option Nat := t.ents.findIdx? Option.isSome

/-- The comparison of `del d[kj]` for the key `kj` of entry `j` itself (`PyDict_DelItem`, `:2925-2936`;
`_PyDict_DelItem_KnownHash_LockHeld`, `:2938-2969`): the hash is the tuple's cached `ob_hash`, which
is `me_hash` (no Python code); `compare_generic` matches entry `j` by identity, and runs `stored == kj`
on every other entry of the same hash. -/
def cmpDel (E : Env) (t : Tab) (j : Nat) (kj : KObj) (hj : Int) (ix : Nat) : Py Bool :=
  if ix = j then .ok true else cmpGeneric E t kj hj ix

/-- `if len(d) >= limit: try: del d[next(iter(d))] except (StopIteration, RuntimeError, KeyError):
pass` (`Lib/re/__init__.py:355-363`, `:367-372`). An empty dict stops at `StopIteration`; the
deletion's lookup walks the probe sequence of the oldest key's hash, so it may raise (a caught class
leaves the dict as it was, any other exception propagates), or find an entry before the oldest that
compares equal to it, which is then the one deleted. -/
def evict (E : Env) (limit : Nat) (t : Tab) : Py Tab :=
  if t.used ≥ limit then
    match firstLive t with
    | none => .ok t
    | some j =>
      match t.entry j with
      | none => .ok t
      | some (kj, hj, _) =>
        match probeLook t (cmpDel E t j kj hj) t.fuel (u64 hj &&& t.mask) (u64 hj) with
        | .error e => if E.delCatch e && e != .modelFuel then .ok t else .error e
        | .ok none => .ok t
        | .ok (some ix) => delItem t hj ix
  else .ok t

/-- `if flags:` for a compiled pattern, `:346`. -/
def truthF : FV → Py Bool
  | .int v => .ok (v ≠ 0)
  | .obj o => o.truth

/-- `flags & DEBUG` (`DEBUG = 128`), `:353`: bit 7 of the two's complement of an `int`. -/
def debugF : FV → Py Bool
  | .int v => .ok (v / 128 % 2 = 1)
  | .obj o => o.band

/-- `_compiler.isstring(pattern)`, `Lib/re/_compiler.py:587-588`: `isinstance(obj, (str, bytes))`. -/
def isstring : MArg → Bool
  | .str _ _ | .bytes _ _ => true
  | _ => false

/-- The source a `str` or `bytes` pattern hands to `_compiler.compile`. -/
def srcOf : MArg → Src
  | .str c s => ⟨c, false, s⟩
  | .bytes c s => ⟨c, true, s⟩
  | _ => ⟨"", false, []⟩

/-- The tail of `_compile`, `:363-374`: `_cache[key] = p`; then the eviction from `_cache2` when it
holds `_MAXCACHE2` or more (its uncaught exception propagates), and `_cache2[key] = p`. -/
def store (E : Env) (kh : Py (Option (KObj × Int))) (p : PObj) (st : St) : Py PObj × St :=
  match setD E kh p st.c1 with
  | .error e => (.error e, st)
  | .ok c1 =>
    match evict E st.max2 st.c2 with
    | .error e => (.error e, { st with c1 })
    | .ok c2 =>
      match setD E kh p c2 with
      | .error e => (.error e, { st with c1, c2 })
      | .ok c2' => (.ok p, { st with c1, c2 := c2' })

/-- `_compile`, `:340-374`, once the `_cache2` lookup has missed (or raised a `KeyError`, which
`except KeyError: pass` swallows). -/
def compileMiss (E : Env) (st : St) (pattern : MArg) (flags : FV) (kh : Py (Option (KObj × Int))) :
    Py PObj × St :=
  match popD E kh st.c1 with
  | .error e => (.error e, st)
  | .ok (some p, c1) => store E kh p { st with c1 }
  | .ok (none, c1) =>
    let st := { st with c1 }
    match pattern with
    | .pat o =>
      match truthF flags with
      | .error e => (.error e, st)
      | .ok true =>
        (.error (.valueError "cannot process flags argument with a compiled pattern"), st)
      | .ok false => (.ok o, st)
    | _ =>
      if !isstring pattern then
        (.error (.typeError "first argument must be string or compiled pattern"), st)
      else
        match E.cc (srcOf pattern) flags with
        | .error e => (.error e, st)
        | .ok q =>
          let p : PObj := ⟨st.next, q⟩
          let st := { st with next := st.next + 1 }
          match debugF flags with
          | .error e => (.error e, st)
          | .ok true => (.ok p, st)
          | .ok false =>
            match evict E st.max1 st.c1 with
            | .error e => (.error e, st)
            | .ok c1 => store E kh p { st with c1 }

/-- `_compile(pattern, flags)`, `Lib/re/__init__.py:332-374`. `E.cc` is `_compiler.compile`; the
pattern it returns gets the identity `st.next`. -/
def compileM (E : Env) (st : St) (pattern : MArg) (flags0 : FArg) : Py PObj × St :=
  let flags := flagsValue flags0
  let kh := keyHash E pattern flags
  match getD E kh st.c2 with
  | .ok (some p) => (.ok p, st)
  | .error e => if E.isKE e then compileMiss E st pattern flags kh else (.error e, st)
  | .ok none => compileMiss E st pattern flags kh

/-! ### Binding the arguments, `Python/ceval.c:1738-1984` -/

/-- A `def`'s parameters: the positional-or-keyword names, how many of the last ones have defaults,
whether it has `*args`, and the keyword-only names (each with a default). -/
structure Sig where
  qual : String
  params : List String
  ndef : Nat
  varargs : Bool
  kwonly : List String

def Sig.names (sg : Sig) : List String := sg.params ++ sg.kwonly

/-- `repr` of a parameter name. -/
def qname (n : String) : String := "'" ++ n ++ "'"

/-- `got an unexpected keyword argument`, `Python/ceval.c:1842-1879`; the suggestion is not rendered,
and there is none to make when the function has no parameters. -/
def unexpectedMsg (sg : Sig) (k : String) : String :=
  (if sg.names.isEmpty then "" else "~") ++ s!"{sg.qual}() got an unexpected keyword argument '{k}'"

/-- `got multiple values for argument`, `Python/ceval.c:1894-1900`. -/
def multipleMsg (qual k : String) : String := s!"{qual}() got multiple values for argument '{k}'"

/-- The keyword loop, `Python/ceval.c:1803-1903`: each keyword names a parameter (else "unexpected",
with a "Did you mean" suggestion when there are parameters to suggest), and that parameter is not
yet bound by one of the first `npos` positional arguments or an earlier keyword. -/
def kwLoop {α : Type} (sg : Sig) (npos : Nat) : List (String × α) → List String → Py Unit
  | [], _ => .ok ()
  | (k, _) :: rest, seen =>
    if !sg.names.contains k then .error (.typeError (unexpectedMsg sg k))
    else if (sg.params.take npos).contains k || seen.contains k then
      .error (.typeError (multipleMsg sg.qual k))
    else kwLoop sg npos rest (k :: seen)

/-- `too_many_positional`, `Python/ceval.c:1616-1672`. -/
def tooManyMsg (sg : Sig) (ngiven kwGiven : Nat) : String :=
  let argc := sg.params.length
  let (sig, plural) :=
    if sg.ndef ≠ 0 then (s!"from {argc - sg.ndef} to {argc}", true) else (s!"{argc}", argc ≠ 1)
  let kwSig :=
    if kwGiven ≠ 0 then
      s!" positional argument{if ngiven ≠ 1 then "s" else ""} (and {kwGiven} keyword-only argument{if kwGiven ≠ 1 then "s" else ""})"
    else ""
  s!"{sg.qual}() takes {sig} positional argument{if plural then "s" else ""} but {ngiven}{kwSig} {if ngiven = 1 ∧ kwGiven = 0 then "was" else "were"} given"

/-- `format_missing`, `Python/ceval.c:1514-1575`. -/
def missingMsg (qual : String) (names : List String) : String :=
  let ns := names.map qname
  let nameStr := match ns with
    | [a] => a
    | [a, b] => a ++ " and " ++ b
    | _ => String.intercalate ", " (ns.take (ns.length - 2)) ++ ", " ++
        ns.getD (ns.length - 2) "" ++ ", and " ++ ns.getD (ns.length - 1) ""
  s!"{qual}() missing {names.length} required positional argument{if names.length = 1 then "" else "s"}: {nameStr}"

/-- The positional parameters below `end_` (the ones without defaults) that neither a positional
argument nor a keyword bound, `Python/ceval.c:1577-1614`. -/
def missingNames {α : Type} (sg : Sig) (args : List α) (kws : List (String × α)) : List String :=
  ((sg.params.take (sg.params.length - sg.ndef)).zipIdx.filter
    (fun (n, i) => i ≥ args.length && (kws.lookup n).isNone)).map (·.1)

/-- `initialize_locals`, `Python/ceval.c:1738-1984`, for a function without `**kwargs` and without
positional-only parameters whose keyword-only parameters all have defaults: the keyword loop, then
the count of positional arguments, then the missing ones. -/
def bindArgs {α : Type} (sg : Sig) (args : List α) (kws : List (String × α)) : Py Unit := do
  let argc := sg.params.length
  kwLoop sg (min args.length argc) kws []
  if args.length > argc ∧ !sg.varargs then
    throw (.typeError (tooManyMsg sg args.length (kws.filter (fun k => sg.kwonly.contains k.1)).length))
  let miss := missingNames sg args kws
  if args.length < argc ∧ miss ≠ [] then
    throw (.typeError (missingMsg sg.qual miss))

/-- The value bound to the parameter at position `j` named `n`: the positional argument there, or the
keyword (`none`: the default). -/
def pick {α : Type} (args : List α) (kws : List (String × α)) (j : Nat) (n : String) : Option α :=
  match args[j]? with
  | some a => some a
  | none => kws.lookup n

/-- A keyword-only parameter's value. -/
def pickKw {α : Type} (kws : List (String × α)) (n : String) : Option α := kws.lookup n

/-! ### The public functions, `Lib/re/__init__.py:163-297` -/

/-- How the model reads an argument object as `_compile`'s `pattern` and `flags`, and whether it is
`_zero_sentinel` (by identity). -/
structure View (α : Type) where
  pat : α → MArg
  flags : α → FArg
  isZs : α → Bool

/-- An argument handed on to a `Pattern` method: an object of the call, or the `_zero_sentinel` default
of `count` or `maxsplit`. -/
inductive Arg (α : Type) where
  | val (a : α)
  | zs
  deriving Repr, DecidableEq

/-- `name(pattern, string, flags=0)` whose body is `return _compile(pattern, flags).name(string)`. -/
def sig3 (q : String) : Sig := ⟨q, ["pattern", "string", "flags"], 1, false, []⟩

/-- The flags of a function whose `flags` defaults to `0` (or to `_zero_sentinel`, an `int` equal to
`0` that is not a `RegexFlag`). -/
def flagsOr {α : Type} (V : View α) : Option α → FArg
  | some a => V.flags a
  | none => .int 0

/-- `_compile(pattern, flags).name(*rest)`: the compile, then the method, which does not change the
module state (`Pattern.prefixmatch`, `fullmatch`, `search`, `findall`, `finditer` and `split` call no
code of the `re` module). -/
def thenCall {α R : Type} (E : Env) (call : PObj → String → List (Arg α) → Py R)
    (st : St) (pattern : MArg) (flags : FArg) (name : String) (rest : List (Arg α)) : Py R × St :=
  match compileM E st pattern flags with
  | (.error e, st) => (.error e, st)
  | (.ok o, st) => (call o name rest, st)

/-- `_compile(pattern, flags).name(*rest)` with a method that may change the module state:
`Pattern.sub` and `Pattern.subn` call `re._compile_template` for a replacement string with a
backslash (`pattern_subx`, `Modules/_sre/sre.c:1228-1274`, through `compile_template`, `:1169-1223`), which changes its `lru_cache`, and may run Python
code (a callable `repl`) that changes anything. -/
def thenCallS {α R : Type} (E : Env) (call : PObj → String → List (Arg α) → St → Py R × St)
    (st : St) (pattern : MArg) (flags : FArg) (name : String) (rest : List (Arg α)) : Py R × St :=
  match compileM E st pattern flags with
  | (.error e, st) => (.error e, st)
  | (.ok o, st) => call o name rest st

/-- `prefixmatch`, `fullmatch`, `search`, `findall`, `finditer`, `Lib/re/__init__.py:163-166`,
`171-174`, `176-179`, `272-280`, `282-287`: bind `(pattern, string, flags=0)`, then
`return _compile(pattern, flags).name(string)`. -/
def oneShot {α R : Type} [Inhabited α] (name : String) (E : Env)
    (call : PObj → String → List (Arg α) → Py R) (V : View α) (st : St) (args : List α)
    (kws : List (String × α)) : Py R × St :=
  match bindArgs (sig3 name) args kws with
  | .error e => (.error e, st)
  | .ok () =>
    let pattern := (pick args kws 0 "pattern").getD default
    let string := (pick args kws 1 "string").getD default
    let flags := pick args kws 2 "flags"
    thenCall E call st (V.pat pattern) (flagsOr V flags) name [.val string]

/-- `prefixmatch`, `Lib/re/__init__.py:163-166` (`match` is the same function, `:169`). -/
def prefixmatch {α R : Type} [Inhabited α] := @oneShot α R _ "prefixmatch"
/-- `fullmatch`, `Lib/re/__init__.py:171-174`. -/
def fullmatch {α R : Type} [Inhabited α] := @oneShot α R _ "fullmatch"
/-- `search`, `Lib/re/__init__.py:176-179`. -/
def search {α R : Type} [Inhabited α] := @oneShot α R _ "search"
/-- `findall`, `Lib/re/__init__.py:272-280`. -/
def findall {α R : Type} [Inhabited α] := @oneShot α R _ "findall"
/-- `finditer`, `Lib/re/__init__.py:282-287`. -/
def finditer {α R : Type} [Inhabited α] := @oneShot α R _ "finditer"

/-- `compile(pattern, flags=0)`, `Lib/re/__init__.py:289-291`: `return _compile(pattern, flags)`. -/
def compileF {α : Type} [Inhabited α] (E : Env) (V : View α) (st : St)
    (args : List α) (kws : List (String × α)) : Py PObj × St :=
  match bindArgs ⟨"compile", ["pattern", "flags"], 1, false, []⟩ args kws with
  | .error e => (.error e, st)
  | .ok () =>
    compileM E st (V.pat ((pick args kws 0 "pattern").getD default)) (flagsOr V (pick args kws 1 "flags"))

/-- `x is not _zero_sentinel` for a keyword-only value (`none`: not passed, the default sentinel). -/
def isSetB {α : Type} (V : View α) : Option α → Bool
  | some a => !V.isZs a
  | none => false

/-- A keyword-only value handed on: `_zero_sentinel` unless another object was passed. -/
def asArgO {α : Type} (V : View α) : Option α → Arg α
  | some a => if V.isZs a then .zs else .val a
  | none => .zs

/-- A call `warnings.warn(message, category, stacklevel=n)`: the category by its class name (classes
by identity). -/
structure WCall where
  msg : String
  category : String
  stacklevel : Nat
  deriving Repr, DecidableEq

/-- The `*args` handling of `sub`, `subn` and `split`, `Lib/re/__init__.py:192-208` (`:221-238`,
`:250-267`): `first` is `count` or `maxsplit`, `least` the number of required parameters. The values,
`none` for `_zero_sentinel`; then, when `*args` is not empty, `import warnings` (already imported:
no effect) and `warnings.warn("'<first>' is passed as positional argument", DeprecationWarning,
stacklevel=2)`, the callback `warn`: Python code that may raise (an `error` filter) and may change
the module state (a `showwarning` hook). -/
def shuffle {α : Type} (V : View α) (warn : WCall → St → Py Unit × St) (fn first : String)
    (least : Nat) (args : List α) (kwFirst kwFlags : Option α) (st : St) :
    Py (Arg α × Option α) × St :=
  match args with
  | [] => (.ok (asArgO V kwFirst, kwFlags), st)
  | a :: rest =>
    if isSetB V kwFirst then
      (.error (.typeError s!"{fn}() got multiple values for argument '{first}'"), st)
    else
      let tail : Py (Option α) :=
        match rest with
        | [] => .ok kwFlags
        | b :: rest2 =>
          if isSetB V kwFlags then .error (.typeError s!"{fn}() got multiple values for argument 'flags'")
          else if !rest2.isEmpty then
            .error (.typeError s!"{fn}() takes from {least} to {least + 2} positional arguments but {least + 2 + rest2.length} were given")
          else .ok (some b)
      match tail with
      | .error e => (.error e, st)
      | .ok fl =>
        match warn ⟨s!"'{first}' is passed as positional argument", "DeprecationWarning", 2⟩ st with
        | (.error e, st) => (.error e, st)
        | (.ok (), st) => (.ok (if V.isZs a then .zs else .val a, fl), st)

/-- The flags `_compile` gets: a value that is `_zero_sentinel` is the `int` `0`. -/
def flagsZ {α : Type} (V : View α) : Option α → FArg
  | some a => if V.isZs a then .int 0 else V.flags a
  | none => .int 0

/-- `sub` and `subn`, `Lib/re/__init__.py:185-210` and `213-240`: bind
`(pattern, repl, string, *args, count=_zero_sentinel, flags=_zero_sentinel)`, sort out `*args`, then
`return _compile(pattern, flags).name(repl, string, count)`, the method being free to change the
module state. -/
def subLike {α R : Type} [Inhabited α] (name : String) (E : Env)
    (call : PObj → String → List (Arg α) → St → Py R × St) (V : View α)
    (warn : WCall → St → Py Unit × St) (st : St) (args : List α) (kws : List (String × α)) :
    Py R × St :=
  match bindArgs ⟨name, ["pattern", "repl", "string"], 0, true, ["count", "flags"]⟩ args kws with
  | .error e => (.error e, st)
  | .ok () =>
    let pattern := (pick args kws 0 "pattern").getD default
    let repl := (pick args kws 1 "repl").getD default
    let string := (pick args kws 2 "string").getD default
    match shuffle V warn name "count" 3 (args.drop 3) (pickKw kws "count") (pickKw kws "flags") st with
    | (.error e, st) => (.error e, st)
    | (.ok (count, flags), st) =>
      thenCallS E call st (V.pat pattern) (flagsZ V flags) name [.val repl, .val string, count]

/-- `sub`, `Lib/re/__init__.py:185-210`. -/
def sub {α R : Type} [Inhabited α] := @subLike α R _ "sub"
/-- `subn`, `Lib/re/__init__.py:213-240`. -/
def subn {α R : Type} [Inhabited α] := @subLike α R _ "subn"

/-- `split`, `Lib/re/__init__.py:243-269`: bind
`(pattern, string, *args, maxsplit=_zero_sentinel, flags=_zero_sentinel)`, sort out `*args`, then
`return _compile(pattern, flags).split(string, maxsplit)`. -/
def split {α R : Type} [Inhabited α] (E : Env)
    (call : PObj → String → List (Arg α) → Py R) (V : View α) (warn : WCall → St → Py Unit × St)
    (st : St) (args : List α) (kws : List (String × α)) : Py R × St :=
  match bindArgs ⟨"split", ["pattern", "string"], 0, true, ["maxsplit", "flags"]⟩ args kws with
  | .error e => (.error e, st)
  | .ok () =>
    let pattern := (pick args kws 0 "pattern").getD default
    let string := (pick args kws 1 "string").getD default
    match shuffle V warn "split" "maxsplit" 2 (args.drop 2) (pickKw kws "maxsplit") (pickKw kws "flags") st with
    | (.error e, st) => (.error e, st)
    | (.ok (maxsplit, flags), st) =>
      thenCall E call st (V.pat pattern) (flagsZ V flags) "split" [.val string, maxsplit]

/-- `purge()`, `Lib/re/__init__.py:293-297`: `_cache.clear()`, `_cache2.clear()` (each back to `Py_EMPTY_KEYS`, `clear_lock_held`, `Objects/dictobject.c:3080-3124`),
`_compile_template.cache_clear()` (which also zeroes the hit and miss counts,
`Modules/_functoolsmodule.c:1796-1812`). -/
def purge {α : Type} (st : St) (args : List α) (kws : List (String × α)) : Py Unit × St :=
  match bindArgs ⟨"purge", [], 0, false, []⟩ args kws with
  | .error e => (.error e, st)
  | .ok () => (.ok (), { st with c1 := .emptyKeys, c2 := .emptyKeys, tpl := emptyC })

/-! ### `escape`, `Lib/re/__init__.py:299-315` -/

/-- `_special_chars_map`, `:305`: the code points of `()[]{}?*+-|^$\.&~#`, space, `\t`, `\n`, `\r`,
`\v` and `\f`. -/
def specialSet : List Nat :=
  [40, 41, 91, 93, 123, 125, 63, 42, 43, 45, 124, 94, 36, 92, 46, 38, 126, 35, 32, 9, 10, 13, 11, 12]

/-- `str.translate(_special_chars_map)`. -/
def translate (s : List Nat) : List Nat :=
  s.flatMap fun c => if specialSet.contains c then [92, c] else [c]

/-- The `pattern` of `escape`: an instance of `str`, a bytes-like object (its bytes), or another
object (its class). -/
inductive EArg where
  | str (s : List Nat)
  | buf (b : List Nat)
  | obj (cls : String)
  deriving Repr, DecidableEq

/-- The result of `escape`: a `str` or a `bytes`. -/
inductive EOut where
  | str (s : List Nat)
  | bytes (b : List Nat)
  deriving Repr, DecidableEq

/-- `.encode('latin1')`, which fails on a code point above 255. -/
def latin1 (s : List Nat) : Py (List Nat) :=
  if s.all (· < 256) then .ok s
  else .error (.named "UnicodeEncodeError" "~'latin-1' codec can't encode character")

/-- `escape(pattern)`, `Lib/re/__init__.py:307-315`, after binding `(pattern)`. `str(pattern, 'latin1')`
decodes a bytes-like object byte for byte and refuses anything else,
`Objects/unicodeobject.c:3467-3517` (`PyUnicode_FromEncodedObject`, message `:3501`). -/
def escapeBody (p : EArg) : Py EOut :=
  match p with
  | .str s => .ok (.str (translate s))
  | .buf b => do
    let d := b
    let r ← latin1 (translate d)
    return .bytes r
  | .obj cls => .error (.typeError s!"decoding to str: need a bytes-like object, {cls} found")

def escapeF {α : Type} [Inhabited α] (V : α → EArg) (args : List α) (kws : List (String × α)) :
    Py EOut :=
  match bindArgs ⟨"escape", ["pattern"], 0, false, []⟩ args kws with
  | .error e => .error e
  | .ok () => escapeBody (V ((pick args kws 0 "pattern").getD default))

/-! ### `_compile_template` and `_pickle` -/

/-- The `repl` of `_compile_template`: a `str`, a hashable bytes-like object, an object whose hash
raises `TypeError` (`unhashable type: ...`), or another hashable object. -/
inductive RArg where
  | str (s : List Nat)
  | bytes (s : List Nat)
  | unhashable (cls : String)
  | obj (cls : String)
  deriving Repr, DecidableEq

/-- The `lru_cache` key of a call `(pattern, repl)` with two positional arguments: the tuple of both,
`Modules/_functoolsmodule.c:1237-1295`. -/
def tkeyOf (p : Pat) (r : RArg) : TKey :=
  (⟨p.flags, p.isbytes, p.code.toList, p.pattern⟩, match r with
    | .str s => .str s
    | .bytes s => .bytes s
    | .unhashable c => .unhashable c
    | .obj c => .obj c)

/-- The exception hashing the key raises: `unhashable type: 'cls'`. -/
def tkeyErr (k : TKey) : Option PyExc :=
  match k.2 with
  | .unhashable c => some (.typeError s!"unhashable type: '{c}'")
  | _ => none

/-- `_sre.template(pattern, template)`, `Modules/_sre/sre.c:1724-1774`: the list must have an odd
length; the group indices are `Nat` here, so the negative-index check never fires. -/
def sreTemplate (id : Nat) (items : List TItem) : Py TObj :=
  if items.length % 2 = 0 ∨ items.length < 1 then .error (.typeError "invalid template")
  else .ok ⟨id, items⟩

/-- The body of `_compile_template(pattern, repl)`, `Lib/re/__init__.py:377-379`:
`_sre.template(pattern, _parser.parse_template(repl, pattern))`. `Tokenizer(repl)` takes a `str`, or
decodes a bytes-like object as latin-1, and refuses anything else (`Lib/re/_parser.py:231-239`). -/
def templateBody (id : Nat) (p : Pat) (r : RArg) : Py TObj := do
  let (istext, s) ← match r with
    | .str s => pure (true, s)
    | .bytes s => pure (false, s)
    | .unhashable c | .obj c =>
      (.error (.typeError s!"decoding to str: need a bytes-like object, {c} found") : Py (Bool × List Nat))
  let items ← parseTemplate istext s p.groups p.groupindex
  sreTemplate id items

/-- The `Prog` of a call: the body runs to a value or an exception; it does not re-enter the cache. -/
def progOf (r : Py TObj) : Prog TKey TObj :=
  match r with
  | .ok t => .ret t
  | .error e => .raise e

/-- `_compile_template`, `Lib/re/__init__.py:376-379`: `@functools.lru_cache(_MAXCACHE)` (512) around
the body, through the C wrapper `callC` (`Modules/_functoolsmodule.c:1589-1617`). A new template gets
the identity `st.tnext`. -/
def compileTemplate (st : St) (p : Pat) (r : RArg) : Py TObj × St :=
  let cfg : Cfg TKey TObj :=
    ⟨512, fun _ _ => progOf (templateBody st.tnext p r),
      ⟨fun k _ => tkeyErr k, fun k _ => tkeyErr k, fun _ _ => none, fun k _ => tkeyErr k⟩, default⟩
  let (res, tpl) := callC cfg 3 (tkeyOf p r) st.tpl
  let made := match res with
    | .ok _ => tpl.misses != st.tpl.misses
    | .error _ => false
  (res, { st with tpl, tnext := if made then st.tnext + 1 else st.tnext })

/-- `_pickle(p)`, `Lib/re/__init__.py:385-386`: `return _compile, (p.pattern, p.flags)`. `g` is the
module global `_compile` as found at the call, and `ga` reads an attribute of `p`; the global first,
then `p.pattern`, then `p.flags`. -/
def pickle {γ β : Type} (g : γ) (ga : String → Py β) : Py (γ × β × β) := do
  let a ← ga "pattern"
  let b ← ga "flags"
  return (g, a, b)

/-- The attributes `pattern` and `flags` of a compiled pattern (`pattern` is the source, or `None`). -/
inductive PAttr where
  | src (s : Option (List Nat))
  | flags (f : Nat)
  deriving Repr, DecidableEq

/-- `getattr(p, name)` for a compiled pattern, `Modules/_sre/sre.c:3194-3203` (`pattern_members`: `pattern` :3195-3196, `flags` :3197-3198), or another object
(its class), which has neither attribute. -/
def patAttr (p : Option Pat) (cls : String) (name : String) : Py PAttr :=
  match p with
  | some q =>
    if name = "pattern" then .ok (.src q.pattern)
    else if name = "flags" then .ok (.flags q.flags)
    else .error (.named "AttributeError" s!"'re.Pattern' object has no attribute '{name}'")
  | none => .error (.named "AttributeError" ("'" ++ cls ++ "' object has no attribute '" ++ name ++ "'"))

end PyLean.TextLibs.Re.Mod
