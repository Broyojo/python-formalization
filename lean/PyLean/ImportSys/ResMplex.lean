import PyLean.ImportSys.ResReaders

/-!
`importlib.resources` (CPython 3.15.2), the iterating bodies of `readers.py` and
`_itertools.py`: `remove_duplicates` (`readers.py:17-18`, with the C `OrderedDict.fromkeys` and
`OrderedDict` iterator it runs), `MultiplexedPath.__init__` (`:71-77`), `iterdir` (`:79-83`, with
`sorted`'s key loop, `itertools.groupby` and the `map`/generator around it), `joinpath`
(`:97-103`), `_follow` (`:105-122`, with `itertools.tee`), `NamespaceReader.__init__`
(`:137-140`) and `_itertools.only` (`_itertools.py:2-38`).

The internal objects these bodies create (the `OrderedDict`, its iterator, the `groupby`, its
`_grouper`s, the `tee`s) are reachable by no user code, so they are Lean data threaded through
the code, not objects of the dispatcher: the `OrderedDict` and the `groupby` are values, the
`groupby` and the `tee` buffer ride along the interpreter state (`R (S × σ) O`). Every callback
on a user object (`__hash__`, `__eq__` and its truth, `__iter__`/`__next__`, `name`, `is_dir`,
`__repr__`, `__bool__`, `__str__`) goes through the dispatcher `d` or the externals `MX`, may
raise and may change the state.

The dict under the `OrderedDict` is modelled with its index table and probe sequence (a slot can
be probed, and its key compared, more than once). Scope (stated limits): the comparison phase of `list.sort` on keys that are not all
exact `str` is the external `MX.sortRest` (its comparison sequence is `ListSort`'s model).
`NamespaceReader._resolve` on an item that is not an exact `str` is `MX.resolveOther`.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O β γ σ : Type}

/-- The externals of this file. -/
structure MX (S O : Type) where
  /-- `PyObject_Hash(v)`: `__hash__` (may raise), its result as a `Py_hash_t` (`-1` read as
  `-2`, `Objects/typeobject.c` `slot_tp_hash`). -/
  hash : V O → R S O Int
  /-- `a is b`. -/
  isId : V O → V O → Bool
  /-- The comparison phase of `list.sort` (`Objects/listobject.c:3040-3200`) on `(key, item)`
  pairs whose keys are not all exact `str`: the items in sorted order, or the exception a
  user `__lt__` raised. -/
  sortRest : List (V O × V O) → R S O (List (V O))
  /-- `raise v` (`do_raise`, `Python/ceval.c`): the exception it raises (an exception class is
  called with no arguments, which may raise; an instance is raised as is; anything else gives
  `TypeError('exceptions must derive from BaseException')`). -/
  raiseObj : V O → R S O (PE O)
  /-- `NamespaceReader._resolve(item)` for an item that is not an exact `str`. -/
  resolveOther : V O → R S O (V O)

/-! ### Product state: code that also carries internal data `σ` -/

/-- Code on `S` run with internal data alongside (unchanged by it). -/
def RE.lift1 {X : Type} (x : RE S X β) : RE (S × σ) X β := fun p =>
  match x p.1 with
  | (s1, r) => ((s1, p.2), r)

def RE.getL {X : Type} : RE (S × σ) X σ := fun p => (p, .ok p.2)

def RE.putL {X : Type} (g : σ) : RE (S × σ) X Unit := fun p => ((p.1, g), .ok ())

@[simp] theorem RE.lift1_apply {X : Type} (x : RE S X β) (s : S) (g : σ) :
    (RE.lift1 x : RE (S × σ) X β) (s, g) =
      (match x s with | (s1, r) => ((s1, g), r)) := rfl
@[simp] theorem RE.getL_apply {X : Type} (p : S × σ) : (RE.getL : RE (S × σ) X σ) p = (p, .ok p.2) := rfl
@[simp] theorem RE.putL_apply {X : Type} (g : σ) (p : S × σ) :
    (RE.putL g : RE (S × σ) X Unit) p = ((p.1, g), .ok ()) := rfl

/-- `PyIter_Next`/`FOR_ITER`/`list(...)`'s reading of a `next`: an exception that is a
`StopIteration` is the end (`Objects/abstract.c:2873-2893`). -/
def pyNext {T : Type} (x : R T O (Option β)) : R T O (Option β) :=
  catchC "StopIteration" x (fun _ => pure none)

def isExactStr : V O → Bool
  | .str _ => true
  | _ => false

/-- `a == b` for two exact `str`s (`unicode_eq`), else false. -/
def strEqV : V O → V O → Bool
  | .str a, .str b => a == b
  | _, _ => false

/-- `PyObject_RichCompareBool(a, b, Py_EQ)` once identity is ruled out: two exact `str`s compare
without user code (`unicode_richcompare`); otherwise `a == b` and its truth. -/
def eqNoId (d : D S O) (a b : V O) : R S O Bool :=
  match a, b with
  | .str x, .str y => pure (x == y)
  | _, _ => eqTest d a b

/-- `PyObject_RichCompareBool(a, b, Py_EQ)` (`Objects/object.c`): identity is equality, else
`eqNoId`. -/
def richEqB (d : D S O) (M : MX S O) (a b : V O) : R S O Bool :=
  if M.isId a b then pure true else eqNoId d a b

/-! ### `OrderedDict.fromkeys` and the `OrderedDict` iterator (`Objects/dictobject.c`,
`Objects/odictobject.c`) -/

/-- The dict part of an `OrderedDict`: its entries `(key, hash)` in insertion order
(`dk_entries`; nothing is deleted while `fromkeys` runs), the index table (`dk_indices`: slot to
entry index, `none` is `DKIX_EMPTY`), `dk_log2_size`, whether the table is a `DICT_KEYS_UNICODE`
one, and which keys object it is (`0`: `Py_EMPTY_KEYS`; each new keys object, made by
`insert_to_emptydict` or `dictresize`, has a new number). -/
structure DK (O : Type) where
  ents : List (V O × Int) := []
  idx : Nat → Option Nat := fun _ => none
  log2 : Nat := 3
  uni : Bool := true
  ver : Nat := 0

def updF (f : Nat → Option Nat) (i : Nat) (v : Option Nat) : Nat → Option Nat :=
  fun j => if j = i then v else f j

/-- `(size_t)hash`. -/
def sizeT (h : Int) : Nat := (h % (2 ^ 64 : Int)).toNat

/-- One probe step (`dictobject.c:1082-1121`, `PERTURB_SHIFT` 5): `perturb >>= 5`, then
`i = mask & (i*5 + perturb + 1)`. -/
def probeStep (l i p : Nat) : Nat × Nat := ((5 * i + p / 32 + 1) % 2 ^ l, p / 32)

/-- The probe bound: `perturb` reaches `0` within 13 shifts, after which the sequence visits every
slot of the table. -/
def probeFuel (l : Nat) : Nat := 2 ^ l + 16

/-- `find_empty_slot(keys, hash)` (`dictobject.c:1846-1859`) over an index table. -/
def findEmptyF (l : Nat) (idx : Nat → Option Nat) : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | n + 1, i, p => match idx i with
    | none => i
    | some _ => let (i1, p1) := probeStep l i p; findEmptyF l idx n i1 p1

def findEmpty (l : Nat) (idx : Nat → Option Nat) (h : Int) : Nat :=
  findEmptyF l idx (probeFuel l) (sizeT h % 2 ^ l) (sizeT h)

/-- `build_indices_generic`/`_unicode` (`dictobject.c:2101-2130`): each entry, in order, at the
first empty slot of its probe sequence. -/
def buildIdx (l : Nat) (ents : List (V O × Int)) : Nat → Option Nat :=
  (ents.zipIdx).foldl (fun idx eh => updF idx (findEmpty l idx eh.1.2) (some eh.2)) (fun _ => none)

def DK.usable (dk : DK O) : Int := ((2 ^ dk.log2 * 2) / 3 : Nat) - (dk.ents.length : Int)

/-- `calculate_log2_keysize(minsize)` (`dictobject.c:585-605`): `bit_length(max(minsize, 8) - 1)`. -/
def calcLog2 (m : Nat) : Nat := Nat.log2 (max m 8 - 1) + 1

/-- `dictresize(mp, log2_newsize, unicode)` (`dictobject.c:2156-2290`): a new keys object of that
size with the entries re-indexed by their stored hashes (no user code); `unicode` is dropped when
the old table is not a unicode one. -/
def DK.resize (dk : DK O) (l : Nat) (uni : Bool) : DK O :=
  { dk with log2 := l, uni := uni && dk.uni, ver := dk.ver + 1, idx := buildIdx l dk.ents }

/-- What `do_lookup`'s `check_lookup` is for a table and key: `compare_unicode_unicode`
(`dictobject.c:1161-1173`: identity, or equal hash and text, no user code),
`compare_unicode_generic` (`:1126-1152`: an equal hash, then `PyObject_RichCompareBool`) or
`compare_generic` (`:1182-1206`: identity, then an equal hash and `PyObject_RichCompareBool`).
Its exception propagates. -/
def checkEntry (d : D S O) (M : MX S O) (uni : Bool) (k : V O) (h : Int) (e : V O) (eh : Int) :
    R S O Bool :=
  if uni then
    if isExactStr k then pure (M.isId e k || (eh == h && strEqV e k))
    else if eh = h then eqNoId d e k else pure false
  else if M.isId e k then pure true
  else if eh = h then eqNoId d e k else pure false

/-- The probe loop of `do_lookup` (`dictobject.c:1082-1121`): an empty slot ends the search; an
occupied slot's entry is checked (a slot may be visited more than once while `perturb` is not
yet `0`, and is checked each time). -/
def lookupProbe (d : D S O) (M : MX S O) (dk : DK O) (k : V O) (h : Int) :
    Nat → Nat → Nat → R S O (Option Nat)
  | 0, _, _ => RE.raise fuelE
  | n + 1, i, p =>
    match dk.idx i with
    | none => pure none
    | some ix => match dk.ents[ix]? with
      | none => pure none
      | some (e, eh) => do
        if ← checkEntry d M dk.uni k h e eh then pure (some ix)
        else
          let (i1, p1) := probeStep dk.log2 i p
          lookupProbe d M dk k h n i1 p1

/-- `_Py_dict_lookup(mp, key, hash)` (`dictobject.c:1328-1390`): the entry index found, or `none`
(`DKIX_EMPTY`); the dict cannot change while it runs (nothing reaches it). -/
def dictLookup (d : D S O) (M : MX S O) (dk : DK O) (k : V O) (h : Int) : R S O (Option Nat) :=
  lookupProbe d M dk k h (probeFuel dk.log2) (sizeT h % 2 ^ dk.log2) (sizeT h)

/-- Append an entry at the first empty slot of its probe sequence. -/
def DK.append (dk : DK O) (k : V O) (h : Int) : DK O :=
  { dk with ents := dk.ents ++ [(k, h)],
            idx := updF dk.idx (findEmpty dk.log2 dk.idx h) (some dk.ents.length) }

/-- `_PyDict_SetItem_KnownHash_LockHeld(od, key, None, hash)` (`dictobject.c:2829-2837`): into
`Py_EMPTY_KEYS` `insert_to_emptydict` (`:2054-2090`, no lookup: a size-8 table, the key at slot
`hash & 7`, unicode when the key is an exact `str`); otherwise `insertdict` (`:2001-2050`): the
lookup (its exception propagates); a found key keeps its entry (`replace_value`); a new one goes
through `insert_combined_dict` (`:1868-1910`): a key that is not an exact `str` turns a unicode
table general (`insertion_resize(mp, 0)`), a full table grows (`insertion_resize(mp, 1)`,
`GROWTH_RATE` = `used * 3`), and the entry is appended at its first empty slot. -/
def dictSetItem (d : D S O) (M : MX S O) (dk : DK O) (k : V O) (h : Int) : R S O (DK O) :=
  if dk.ver = 0 then
    pure { ents := [(k, h)], idx := updF (fun _ => none) (sizeT h % 8) (some 0), log2 := 3,
           uni := isExactStr k, ver := 1 }
  else do
    match ← dictLookup d M dk k h with
    | some _ => pure dk
    | none =>
      let dk1 := if dk.uni ∧ !isExactStr k then dk.resize (calcLog2 (3 * dk.ents.length)) false else dk
      let dk2 := if dk1.usable ≤ 0 then dk1.resize (calcLog2 (3 * dk1.ents.length)) true else dk1
      pure (dk2.append k h)

/-- An `OrderedDict`: the dict, the node list (`(key, hash)`, `od_first` to `od_last`),
`od_fast_nodes` (dict entry index to node index), its size, and `od_resize_sentinel` (the keys
object it was built for; `none` is `NULL`). -/
structure OD (O : Type) where
  dk : DK O := {}
  nodes : List (V O × Int) := []
  fast : Nat → Option Nat := fun _ => none
  fastSize : Nat := 0
  sentinel : Option Nat := none

/-- `_odict_get_index_raw` (`odictobject.c:536-556`): the entry index, or `dk_nentries` when the
key is not found. -/
def rawIndex (d : D S O) (M : MX S O) (dk : DK O) (k : V O) (h : Int) : R S O Nat := do
  match ← dictLookup d M dk k h with
  | some i => pure i
  | none => pure dk.ents.length

/-- The node loop of `_odict_resize` (`odictobject.c:575-583`): each node's key looked up again
(user `__eq__` runs), `fast_nodes[i] = node`. -/
def resizeLoop (d : D S O) (M : MX S O) (dk : DK O) :
    List (V O × Int) → Nat → (Nat → Option Nat) → R S O (Nat → Option Nat)
  | [], _, f => pure f
  | (k, h) :: rest, j, f => do
    let i ← rawIndex d M dk k h
    resizeLoop d M dk rest (j + 1) (updF f i (some j))

/-- `_odict_resize` (`odictobject.c:561-595`): a new fast-nodes table for the current keys
object; on an exception the old one stays (the caller then fails). -/
def odResize (d : D S O) (M : MX S O) (od : OD O) : R S O (OD O) := do
  let f ← resizeLoop d M od.dk od.nodes 0 (fun _ => none)
  pure { od with fast := f, fastSize := 2 ^ od.dk.log2, sentinel := some od.dk.ver }

/-- `_odict_get_index` (`odictobject.c:598-615`): resize when the keys object or its size changed,
then the raw index. -/
def odGetIndex (d : D S O) (M : MX S O) (od : OD O) (k : V O) (h : Int) : R S O (Nat × OD O) := do
  let od1 ← if od.sentinel ≠ some od.dk.ver ∨ od.fastSize ≠ 2 ^ od.dk.log2 then odResize d M od
    else pure od
  let i ← rawIndex d M od1.dk k h
  pure (i, od1)

/-- `_odict_add_new_node` (`odictobject.c:682-712`): a node for the key unless `fast_nodes` already
has one at its index. -/
def odAddNewNode (d : D S O) (M : MX S O) (od : OD O) (k : V O) (h : Int) : R S O (OD O) := do
  let (i, od1) ← odGetIndex d M od k h
  match od1.fast i with
  | some _ => pure od1
  | none => pure { od1 with nodes := od1.nodes ++ [(k, h)], fast := updF od1.fast i (some od1.nodes.length) }

/-- `od[key] = None` (`odict_mp_ass_sub` -> `PyODict_SetItem`, `odictobject.c:873-879`,
`:1637-1663`): `PyObject_Hash(key)`, the dict insertion, then the node; when adding the node
fails, `_PyDict_DelItem_KnownHash` (`dictobject.c:2939-2970`) takes the entry out again: its
lookup's exception, or `KeyError(key)` when it finds nothing, replaces the first one (chained). -/
def odSetItem (d : D S O) (M : MX S O) (od : OD O) (k : V O) : R S O (OD O) := do
  let h ← M.hash k
  let dk ← dictSetItem d M od.dk k h
  let od1 := { od with dk := dk }
  RE.catchIf (fun _ => true) (odAddNewNode d M od1 k h) (fun e => do
    match ← dictLookup d M od1.dk k h with
    | none => RE.raise (mkEA "KeyError" [k])
    | some _ => RE.raise e)

/-- The loop of `_PyDict_FromKeys` for a dict subclass (`dictobject.c:3558-3575`): `PyIter_NextItem`
(a `StopIteration` is the end, any other exception propagates), then `PyObject_SetItem(d, key,
None)`. `step` is the source's `next`. Fuel bounds the loop. -/
def fromKeysLoop (d : D S O) (M : MX S O) (step : γ → R S O (Option (V O × γ))) :
    Nat → γ → OD O → R S O (OD O)
  | 0, _, _ => RE.raise fuelE
  | n + 1, g, od => do
    match ← step g with
    | none => pure od
    | some (k, g1) => do
      let od1 ← odSetItem d M od k
      fromKeysLoop d M step n g1 od1

/-- The `OrderedDict` iterator (`odictiter_new`, `odictobject.c:1939-1975`): the dict and
`di_current` (the first node's key). -/
abbrev OIt (O : Type) := OD O × Option (V O)

def odIterNew (od : OD O) : OIt O := (od, od.nodes.head?.map (·.1))

/-- `odictiter_nextkey` (`odictobject.c:1740-1790`; the `od_state` and size checks always pass:
nothing can reach the dict): no current key is the end; else `_odict_find_node` (`:633-648`):
an empty dict or a missing node is `KeyError(key)`, else `PyObject_Hash(key)` (may raise) and
the index (may resize and look keys up); the key is returned and the next current key is that of
the node after the one found. -/
def odIterNext (d : D S O) (M : MX S O) : OIt O → R S O (Option (V O × OIt O))
  | (_, none) => pure none
  | (od, some cur) =>
    if od.nodes.isEmpty then RE.raise (mkEA "KeyError" [cur])
    else do
      let h ← M.hash cur
      let (i, od1) ← odGetIndex d M od cur h
      match od1.fast i with
      | none => RE.raise (mkEA "KeyError" [cur])
      | some j => pure (some (cur, (od1, (od1.nodes[j + 1]?).map (·.1))))

/-- `OrderedDict.fromkeys(src)` then `iter()` of it, for a source given by its `next`. -/
def removeDupsFrom (d : D S O) (M : MX S O) (fuel : Nat) (step : γ → R S O (Option (V O × γ)))
    (g0 : γ) : R S O (OIt O) := do
  let od ← fromKeysLoop d M step fuel g0 {}
  pure (odIterNew od)

/-- `next` of an iterator object, as `PyIter_NextItem` reads it. -/
def iterStep (d : D S O) (it : V O) (_ : Unit) : R S O (Option (V O × Unit)) := do
  match ← pyNext (d.next it) with
  | none => pure none
  | some k => pure (some (k, ()))

/-- `next` of a tuple's iterator (no user code). -/
def tupleStep : List (V O) → R S O (Option (V O × List (V O)))
  | [] => pure none
  | x :: xs => pure (some (x, xs))

/-- `remove_duplicates(items)`, `readers.py:17-18`: `iter(collections.OrderedDict.fromkeys(items))`
(`OrderedDict()` is made first, then `iter(items)`, `dictobject.c:3417-3510`). -/
def removeDuplicates (d : D S O) (M : MX S O) (fuel : Nat) (items : V O) : R S O (OIt O) := do
  let it ← d.iter items
  removeDupsFrom d M fuel (iterStep d it) ()

/-! ### `MultiplexedPath.__init__` -/

/-- `list(map(_ensure_traversable, it))` over the `OrderedDict` iterator: each `map` step takes the
next key and converts it; a `StopIteration` from either ends the list (`list_extend`). -/
def mapEnsureLoop (d : D S O) (X : Ext S O) (M : MX S O) :
    Nat → OIt O → List (V O) → R S O (List (V O))
  | 0, _, _ => RE.raise fuelE
  | n + 1, it, acc => do
    let step : R S O (Option (V O × OIt O)) := do
      match ← odIterNext d M it with
      | none => pure none
      | some (k, it1) => do
        let v ← ensureTraversable d X k
        pure (some (v, it1))
    match ← pyNext step with
    | none => pure acc
    | some (v, it1) => mapEnsureLoop d X M n it1 (acc ++ [v])

/-- `all(path.is_dir() for path in self._paths)`: the generator calls `is_dir` (a
`StopIteration` there becomes `RuntimeError`, PEP 479); `all` tests each result's truth (outside
the frame) and stops at the first false one. -/
def allIsDir (d : D S O) : List (V O) → R S O Bool
  | [] => pure true
  | p :: ps => do
    let r ← genGuard (callm d p "is_dir" [])
    if ← d.truth r then allIsDir d ps else pure false

def mplexEmptyMsg : String := "MultiplexedPath must contain at least one path"
def mplexNotDirMsg : String := "MultiplexedPath only supports directories"

/-- `MultiplexedPath(*paths)`, `readers.py:71-77`:
`self._paths = list(map(_ensure_traversable, remove_duplicates(paths)))` (the tuple `paths`
iterated without user code), then `FileNotFoundError` when empty, then `NotADirectoryError` unless
every path's `is_dir()` is true. The instance is `mplex paths`. -/
def mplexInit (d : D S O) (X : Ext S O) (M : MX S O) (fuel : Nat) (paths : List (V O)) :
    R S O (V O) := do
  let it ← removeDupsFrom d M fuel tupleStep paths
  let ps ← mapEnsureLoop d X M fuel it []
  if ps.isEmpty then RE.raise (mkE "FileNotFoundError" mplexEmptyMsg)
  else if ← allIsDir d ps then pure (.mplex ps)
  else RE.raise (mkE "NotADirectoryError" mplexNotDirMsg)

/-! ### `_itertools.only` -/

def onlyMsg (a b : UStr) : UStr :=
  u "Expected exactly one item in iterable, but got " ++ a ++ u ", " ++ b ++ u ", and perhaps more."

/-- The body of `only` after `it = iter(iterable)` (`_itertools.py:25-38`), over the iterator's
`next` `nx`: `first_value = next(it, default)`; `try: next(it) except StopIteration: pass`; a
second value: `msg` (`repr` of both, in order), then `raise too_long or ValueError(msg)` (the
truth of `too_long`, `None` false without user code). -/
def onlyBody {T : Type} (nx : R T O (Option (V O))) (repr : V O → R T O UStr)
    (truth : V O → R T O Bool) (raiseObj : V O → R T O (PE O)) (dflt tooLong : V O) :
    R T O (V O) := do
  let first ← match ← pyNext nx with
    | none => pure dflt
    | some v => pure v
  match ← pyNext nx with
  | none => pure first
  | some second => do
    let a ← repr first
    let b ← repr second
    let tl ← match tooLong with
      | .none => pure false
      | v => truth v
    if tl then do
      let e ← raiseObj tooLong
      RE.raise e
    else RE.raise (mkEA "ValueError" [.str (onlyMsg a b)])

/-- `only(iterable, default, too_long)`, `_itertools.py:2-38`. -/
def only (d : D S O) (M : MX S O) (iterable dflt tooLong : V O) : R S O (V O) := do
  let it ← d.iter iterable
  onlyBody (d.next it) d.repr d.truth M.raiseObj dflt tooLong

/-- `def only(iterable, default=None, too_long=None)`. -/
def sigOnly : Sig O :=
  { qn := "only", pos := [("iterable", none), ("default", some .none), ("too_long", some .none)] }

def onlyCall (d : D S O) (M : MX S O) (args : List (V O)) (kw : List (String × V O)) :
    R S O (V O) :=
  callBound sigOnly args kw (fun b =>
    only d M (b.pos.getD 0 .none) (b.pos.getD 1 .none) (b.pos.getD 2 .none))

/-! ### `itertools.tee` and `MultiplexedPath._follow` -/

/-- The three `tee` iterators of `_follow` over one `teedataobject` chain (`itertoolsmodule.c`,
`:740-1060`; the 57-cell links are transparent): the values read so far and each iterator's
position (`subdirs`, `one_dir`, `one_file`). The `running` re-entrancy guard never fires: no
user code can reach these iterators. -/
structure Tee (O : Type) where
  buf : List (V O) := []
  i0 : Nat := 0
  i1 : Nat := 0
  i2 : Nat := 0

def Tee.idx (t : Tee O) : Nat → Nat
  | 0 => t.i0 | 1 => t.i1 | _ => t.i2

def Tee.setIdx (t : Tee O) (j v : Nat) : Tee O :=
  match j with
  | 0 => { t with i0 := v } | 1 => { t with i1 := v } | _ => { t with i2 := v }

/-- `tee_next` of iterator `j` (`itertoolsmodule.c:949-967`, `teedataobject_getitem` `:781-806`):
a value already read, else the lead iterator reads the source with `PyIter_Next` (a
`StopIteration` is the end, the position stays), storing the value. -/
def teeNext (pull : R (S × σ) O (Option (V O))) (j : Nat) : R ((S × σ) × Tee O) O (Option (V O)) := do
  let t ← RE.getL
  match t.buf[t.idx j]? with
  | some v => do RE.putL (t.setIdx j (t.idx j + 1)); pure (some v)
  | none => do
    match ← RE.lift1 (pyNext pull) with
    | none => pure none
    | some v => do
      RE.putL ({ t with buf := t.buf ++ [v] }.setIdx j (t.idx j + 1))
      pure (some v)

/-- `tuple(tee j)` (`PySequence_Tuple` for `cls(*subdirs)`). -/
def teeDrain (pull : R (S × σ) O (Option (V O))) (j : Nat) :
    Nat → List (V O) → R ((S × σ) × Tee O) O (List (V O))
  | 0, _ => RE.raise fuelE
  | n + 1, acc => do
    match ← pyNext (teeNext pull j) with
    | none => pure acc
    | some v => teeDrain pull j n (acc ++ [v])

/-- Run code with a fresh `tee` (`tee(children, 3)`: `iter()` of the `_grouper` is itself, no user
code). -/
def runTee (x : R ((S × σ) × Tee O) O β) : R (S × σ) O β := fun p =>
  match x (p, {}) with
  | ((p1, _), r) => (p1, r)

def lift2 (x : R S O β) : R ((S × σ) × Tee O) O β := RE.lift1 (RE.lift1 x)

/-- `MultiplexedPath._follow(children)`, `readers.py:105-122`, over the `children` iterator's
`next` `pull` (a `_grouper`): `subdirs, one_dir, one_file = tee(children, 3)`;
`try: return only(one_dir)`; `except ValueError:` `try: return cls(*subdirs)`
`except NotADirectoryError: return next(one_file)` (its end raising `StopIteration()`). Each
`except` catches the class and its subclasses from anything inside its `try`. -/
def follow (d : D S O) (X : Ext S O) (M : MX S O) (fuel : Nat)
    (pull : R (S × σ) O (Option (V O))) : R (S × σ) O (V O) :=
  runTee (catchC "ValueError"
    (onlyBody (teeNext pull 1) (fun v => lift2 (d.repr v)) (fun v => lift2 (d.truth v))
      (fun v => lift2 (M.raiseObj v)) .none .none)
    (fun _ => catchC "NotADirectoryError"
      (do
        let items ← teeDrain pull 0 fuel []
        lift2 (mplexInit d X M fuel items))
      (fun _ => do
        match ← teeNext pull 2 with
        | some v => pure v
        | none => RE.raise (mkE0 "StopIteration"))))

/-! ### `itertools.groupby` and `MultiplexedPath.iterdir` -/

/-- A `groupby` over `iter(sorted_list)` with `key=attrgetter('name')`
(`itertoolsmodule.c:430-720`): the list iterator's remaining items, `tgtkey`,
`(currvalue, currkey)` (set and cleared together), `currgrouper` (`0` is `NULL`) and the number
of `_grouper`s made. -/
structure GB (O : Type) where
  rest : List (V O)
  tgt : Option (V O) := none
  curr : Option (V O × V O) := none
  grp : Nat := 0
  ngrp : Nat := 0

/-- The generator's frame state. -/
inductive GenSt where
  | ready
  | running
  | done
  deriving DecidableEq

/-- The state of the map object `iterdir()` returned: its `groupby` and its generator. -/
structure MapSt (O : Type) where
  gb : GB O
  gen : GenSt

/-- Where the interpreter state holds the map's state. -/
structure Lens (S T : Type) where
  get : S → T
  set : S → T → S

/-- The lens laws (a property of the place `L` names, not of any input): reading back what was
written, and a write replacing the previous one. -/
def Lens.Lawful {T : Type} (L : Lens S T) : Prop :=
  (∀ s t, L.get (L.set s t) = t) ∧ (∀ s t t', L.set (L.set s t) t' = L.set s t')

def rdL {T : Type} (L : Lens S T) : R S O T := fun s => (s, .ok (L.get s))
def wrL {T : Type} (L : Lens S T) (t : T) : R S O Unit := fun s => (L.set s t, .ok ())

/-- `groupby_step` (`Modules/itertoolsmodule.c:506-529`) on the map's `groupby`: the next item of
the sorted list (none: the end), then its key `item.name` (any user code; it may re-enter the
map), then `currvalue`/`currkey` stored in the `groupby` as it is after the callback. -/
def gbStepL (d : D S O) (L : Lens S (MapSt O)) : R S O Bool := do
  let m ← rdL L
  match m.gb.rest with
  | [] => pure false
  | v :: r => do
    wrL L { m with gb := { m.gb with rest := r } }
    let k ← d.getattr v "name"
    let m1 ← rdL L
    wrL L { m1 with gb := { m1.gb with curr := some (v, k) } }
    pure true

/-- The loop of `groupby_next` (`Modules/itertoolsmodule.c:532-575`) on the map's `groupby`:
no `currkey`: a step (`:540-541`, `:564-565`); no `tgtkey`: break (`:542-543`); else
`tgtkey == currkey` on the keys read before it (`:549-554`), raising propagates (`:558-559`), false
breaks (`:560-561`), true steps; after the break the key read AFTER the comparison becomes
`tgtkey` and a new `_grouper` is made current (`:567-574`). -/
def gbNextLoopL (d : D S O) (M : MX S O) (L : Lens S (MapSt O)) : Nat → R S O (Option (V O × Nat))
  | 0 => RE.raise fuelE
  | n + 1 => do
    let m ← rdL L
    let brk ← match m.gb.curr, m.gb.tgt with
      | none, _ => pure false
      | some _, none => pure true
      | some (_, ck), some tk => do
        let eq ← richEqB d M tk ck
        pure (!eq)
    if brk then do
      let m1 ← rdL L
      match m1.gb.curr with
      | some (_, ck) => do
        wrL L { m1 with gb := { m1.gb with tgt := some ck, grp := m1.gb.ngrp + 1, ngrp := m1.gb.ngrp + 1 } }
        pure (some (ck, m1.gb.ngrp + 1))
      | none => pure none
    else if ← gbStepL d L then gbNextLoopL d M L n
    else pure none

/-- `groupby.__next__`: `currgrouper = NULL`, then the loop. -/
def gbNextL (d : D S O) (M : MX S O) (L : Lens S (MapSt O)) (fuel : Nat) : R S O (Option (V O × Nat)) := do
  let m ← rdL L
  wrL L { m with gb := { m.gb with grp := 0 } }
  gbNextLoopL d M L fuel

/-- `_grouper.__next__` (`Modules/itertoolsmodule.c:662-696`) of grouper `gid` with target `tk` on
the map's `groupby`: stale (the end) when another grouper is current (`:669-670`); no current value:
`groupby_step` (`:671-674`); then `tgtkey == currkey` (`:681-685`, any user code, which may re-enter
the map and advance the `groupby`): an error or a false result is the end (`:687-689`); a true one
returns `gbo->currvalue` as it is AFTER the comparison, `NULL` (the end) when a re-entrant call
cleared it, and clears `currvalue`/`currkey` (`:691-695`). -/
def grouperNextL (d : D S O) (M : MX S O) (L : Lens S (MapSt O)) (gid : Nat) (tk : V O) : R S O (Option (V O)) := do
  let m ← rdL L
  if m.gb.grp ≠ gid then pure none
  else
    let ok ← match m.gb.curr with
      | none => gbStepL d L
      | some _ => pure true
    if !ok then pure none
    else do
      let m1 ← rdL L
      match m1.gb.curr with
      | none => pure none
      | some (_, ck) => do
        if ← richEqB d M tk ck then do
          let m2 ← rdL L
          match m2.gb.curr with
          | none => pure none
          | some (v2, _) => do
            wrL L { m2 with gb := { m2.gb with curr := none } }
            pure (some v2)
        else pure none

/-- Code on `S` run where `ResMplex.follow` expects code on `S × σ` (`σ = Unit`: the map's state
is in `S`). -/
def liftU (x : R S O β) : R (S × Unit) O β := fun p =>
  match x p.1 with
  | (s1, r) => ((s1, ()), r)

def lowerU (x : R (S × Unit) O β) : R S O β := fun s =>
  match x (s, ()) with
  | ((s1, _), r) => (s1, r)

/-- Run `x`, its exception returned as a value. -/
def tryRL (x : R S O β) : R S O (Except (PE O) β) :=
  RE.catchIf (fun _ => true) (do let v ← x; pure (.ok v)) (fun e => pure (.error e))

/-- `next()` of the map `iterdir()` returned (`map_next`, `Python/bltinmodule.c:1571-1620`), with
re-entrancy: `map_next` calls the generator's `tp_iternext` (`gen_iternext`): running is
`ValueError('generator already executing')`; finished is the end (`NULL` without an exception);
otherwise the frame runs (running), its `FOR_ITER` over the `groupby` (a `StopIteration` from it is
the loop's end, `pyNext`); an exception leaving the frame finishes the generator and propagates;
the loop's end finishes it (the end); a group is yielded (the generator suspended: ready), then
`map_next` calls `self._follow(locs)` (`ResMplex.follow`, over that group's `_grouper`), whose
exception propagates. -/
def mpIterNextL (d : D S O) (X : Ext S O) (M : MX S O) (L : Lens S (MapSt O)) (fuel : Nat) :
    R S O (Option (V O)) := do
  let m ← rdL L
  match m.gen with
  | .running => RE.raise (mkE "ValueError" "generator already executing")
  | .done => pure none
  | .ready => do
    wrL L { m with gen := .running }
    let r ← tryRL (pyNext (gbNextL d M L fuel))
    let m1 ← rdL L
    match r with
    | .error e => do
      wrL L { m1 with gen := .done }
      RE.raise e
    | .ok none => do
      wrL L { m1 with gen := .done }
      pure none
    | .ok (some (k, gid)) => do
      wrL L { m1 with gen := .ready }
      let v ← lowerU (follow d X M fuel (liftU (grouperNextL d M L gid k)))
      pure (some v)


/-- The generator `(child for path in self._paths for child in path.iterdir())` drained by
`sorted` (`PySequence_List`): per path, `path.iterdir()` and `iter()` of it in the frame (a
`StopIteration` there is `RuntimeError`), then its items until the end. -/
def drainIt (d : D S O) : Nat → V O → List (V O) → R S O (List (V O))
  | 0, _, _ => RE.raise fuelE
  | n + 1, it, acc => do
    match ← pyNext (d.next it) with
    | none => pure acc
    | some x => drainIt d n it (acc ++ [x])

def mpChildren (d : D S O) (fuel : Nat) : List (V O) → R S O (List (V O))
  | [] => pure []
  | p :: ps => do
    let c ← genGuard (callm d p "iterdir" [])
    let it ← genGuard (d.iter c)
    let xs ← drainIt d fuel it []
    let rest ← mpChildren d fuel ps
    pure (xs ++ rest)

/-- Code-point order of two `str`s (`unicode_compare`, `unsafe_latin_compare`). -/
def ulex : UStr → UStr → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else ulex as bs

def keyText : V O → UStr
  | .str s => s
  | _ => []

/-- One stable insertion: after every pair whose key is not greater. -/
def insStr (x : V O × V O) : List (V O × V O) → List (V O × V O)
  | [] => [x]
  | y :: ys => if ulex (keyText x.1) (keyText y.1) then x :: y :: ys else y :: insStr x ys

/-- `list.sort` on exact-`str` keys: a stable sort by code points, no user code (the pre-sort
check picks `unsafe_latin_compare` or `unicode`'s own compare, `listobject.c:3040-3110`). -/
def sortStr (ps : List (V O × V O)) : List (V O × V O) := ps.foldl (fun acc x => insStr x acc) []

/-- `sorted(children, key=by_name)` (`bltinmodule.c:2745-2775`, `list_sort_impl`): the keys
`child.name` in order (`listobject.c:3012-3020`; an exception stops the rest), then the sort:
fewer than two items are not compared; exact-`str` keys are sorted without user code; other keys
by `MX.sortRest`. -/
def sortByName (d : D S O) (M : MX S O) (items : List (V O)) : R S O (List (V O)) := do
  let keys ← items.mapM (fun c => d.getattr c "name")
  let ps := keys.zip items
  if items.length < 2 then pure items
  else if keys.all isExactStr then pure ((sortStr ps).map (·.2))
  else M.sortRest ps

/-- `MultiplexedPath.iterdir()`, `readers.py:79-83`: the children of every path drained and
sorted by name at once; the result is the lazy `map`, here its `groupby`'s starting state
(`next` of it is `mpIterNextL`, with the state at a lens). -/
def mpIterdir (d : D S O) (M : MX S O) (fuel : Nat) (paths : List (V O)) : R S O (GB O) := do
  let items ← mpChildren d fuel paths
  let sorted ← sortByName d M items
  pure { rest := sorted }

/-- `MultiplexedPath.iterdir()` (`readers.py:79-83`) making the map at `L`: the children gathered and
sorted at once (`ResMplex.mpIterdir`), then the new map's state: the `groupby` over the sorted
list, the generator created (ready). -/
def mpIterdirL (d : D S O) (M : MX S O) (L : Lens S (MapSt O)) (fuel : Nat) (paths : List (V O)) :
    R S O Unit := do
  let g ← mpIterdir d M fuel paths
  wrL L { gb := g, gen := .ready }

/-! ### `MultiplexedPath.joinpath` and `NamespaceReader.__init__` -/

/-- `MultiplexedPath.joinpath(*descendants)`, `readers.py:97-103`: `super().joinpath(*descendants)`
(`Traversable.joinpath` on `self`, whose `iterdir` merges the paths); a `TraversalError` (or
subclass) falls back to `self._paths[0].joinpath(*descendants)` (`IndexError` when there are no
paths); other exceptions propagate. -/
def mplexJoinpath (d : D S O) (parts : PartsFn S O) (fuel : Nat) (self : V O) (paths : List (V O))
    (descendants : List (V O)) : R S O (V O) :=
  catchC "TraversalError" (travJoinpath d parts fuel self descendants) (fun _ =>
    match paths with
    | p :: _ => callm d p "joinpath" descendants
    | [] => RE.raise (mkE "IndexError" "list index out of range"))

/-- `sub in s` for `str`s. -/
def isInfixU (p s : UStr) : Bool :=
  (List.range (s.length + 1)).any (fun i => (s.drop i).take p.length == p)

/-- `self._resolve(item)`: the `str` model, or `MX.resolveOther`. -/
def resolveItem (d : D S O) (X : Ext S O) (M : MX S O) : V O → R S O (V O)
  | .str t => nsResolve d X t
  | v => M.resolveOther v

/-- `filter(bool, map(self._resolve, it))`'s `next` (`filter_next`, `bltinmodule.c`): items until
one whose resolution is true (`PyObject_IsTrue`). -/
def nsFilterNext (d : D S O) (X : Ext S O) (M : MX S O) (it : V O) : Nat → R S O (Option (V O))
  | 0 => RE.raise fuelE
  | n + 1 => do
    match ← d.next it with
    | none => pure none
    | some item => do
      let r ← resolveItem d X M item
      if ← d.truth r then pure (some r) else nsFilterNext d X M it n

/-- `tuple(...)` of that filter (`PySequence_Tuple` for `MultiplexedPath(*...)`): a
`StopIteration` from any step ends it. -/
def nsCollect (d : D S O) (X : Ext S O) (M : MX S O) (it : V O) :
    Nat → List (V O) → R S O (List (V O))
  | 0, _ => RE.raise fuelE
  | n + 1, acc => do
    match ← pyNext (nsFilterNext d X M it (n + 1)) with
    | none => pure acc
    | some v => nsCollect d X M it n (acc ++ [v])

/-- `NamespaceReader(namespace_path)`, `readers.py:137-140`: `str(namespace_path)` (its `__str__`
returning an exact `str`); without `'NamespacePath'` in it `ValueError('Invalid path')`; else
`iter(namespace_path)` (at `map`'s creation), the truthy resolutions collected, and
`MultiplexedPath(*them)`. The instance is `nsReader path`. -/
def nsReaderInit (d : D S O) (X : Ext S O) (M : MX S O) (fuel : Nat) (np : V O) : R S O (V O) := do
  let s ← X.strOf np
  if !isInfixU (u "NamespacePath") s then RE.raise (mkE "ValueError" "Invalid path")
  else do
    let it ← d.iter np
    let items ← nsCollect d X M it fuel []
    let mp ← mplexInit d X M fuel items
    pure (.nsReader mp)

end PyLean.ImportSys.Rsrc
