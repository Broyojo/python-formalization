import PyLean.DictSet.DictOps

/-!
`dict.__sizeof__` (CPython 3.15.2, `Objects/dictobject.c:5087-5150`): `_PyDict_KeysSize`,
`_PyDict_SizeOf_LockHeld`, `_PyDict_SizeOf`, `dict___sizeof___impl`.

`_PyDict_SizeOf_LockHeld` reads two things the table model does not hold: the type's
`tp_basicsize` (48 for `dict`, 56 for `frozendict`, more for a subclass with `__slots__`) and the
keys object's reference count, which decides whether the keys are charged to this dict. Both are
inputs. The reference count is 1 for a combined table's own keys (`_PyDict_CheckConsistency`,
:717), immortal for `Py_EMPTY_KEYS` (:637), and at least 2 for shared keys while their class holds
them (`ht_cached_keys`); after the class is freed a split dict is their only owner, and the count
is 1 (checked on 3.15.2: an orphaned instance dict's `__sizeof__` grows from 280 to 1048 when its
class is collected).
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- `_PyDict_KeysSize` (:5126-5135) is `Keys.bytes` (`Table.lean`): `sizeof(PyDictKeysObject)` (32),
`1 << dk_log2_index_bytes` (as `new_keys_object` chose it, :803-816, and 3 for `Py_EMPTY_KEYS`,
:638), and `USABLE_FRACTION(DK_SIZE)` entries of 24 bytes (`DICT_KEYS_GENERAL`) or 16. -/
def pyDictKeysSize {W : Type} (k : Keys K W) : Nat :=
  let es := if k.kind == .general then 24 else 16
  let size := 32
  let size := size + 2 ^ (if k.isEmpty then 3 else log2IndexBytes k.log2Size)
  size + usableFraction k.size * es

/-- The keys object of a dict's body (`mp->ma_keys`) as `_PyDict_KeysSize` sees it. -/
def bodyKeysSize : Body K V → Nat
  | .combined k => pyDictKeysSize k
  | .split k _ => pyDictKeysSize k

/-- `_PyDict_SizeOf_LockHeld` (:5087-5103). `basicsize` is `_PyObject_SIZE(Py_TYPE(mp))`,
`keysRefcnt` is `mp->ma_keys->dk_refcnt`. -/
def dictSizeOfLockHeld315 (basicsize : Nat) (keysRefcnt : Int) (mp : PyDict K V) : Nat :=
  let res := basicsize
  let res := match mp.body with
    | .split k _ => res + sharedKeysUsableSize k * 8
    | .combined _ => res
  if keysRefcnt = 1 then res + bodyKeysSize mp.body else res

/-- `_PyDict_SizeOf` (:5114-5123): the critical section around `_PyDict_SizeOf_LockHeld`. -/
def dictSizeOf315 (basicsize : Nat) (keysRefcnt : Int) (mp : PyDict K V) : Nat :=
  dictSizeOfLockHeld315 basicsize keysRefcnt mp

/-- `dict___sizeof___impl` (:5143-5147): `PyLong_FromSsize_t`, which fails only for lack of
memory (not modelled). -/
def dictSizeofImpl315 (basicsize : Nat) (keysRefcnt : Int) (mp : PyDict K V) : Py Int :=
  .ok (dictSizeOf315 basicsize keysRefcnt mp : Int)

/-- The reference count of `ma_keys` for a dict whose class (if split) is alive: what the
difftest's dicts have. -/
def stdKeysRefcnt (mp : PyDict K V) : Int :=
  match mp.body with
  | .combined k => if k.isEmpty then -1 else 1
  | .split _ _ => 2

/-- `d.__sizeof__()` for a dict or frozendict of the exact type, class alive. -/
def dictSizeofStd (mp : PyDict K V) : Nat :=
  dictSizeOf315 (if mp.frozen then 56 else 48) (stdKeysRefcnt mp) mp

/-- `d.__sizeof__()`, for every type size, keys reference count and dict: a combined dict that owns
its keys (count 1) is the type's size plus the whole keys object, `32 + 2**log2_index_bytes +
USABLE_FRACTION(2**log2_size)` entries of 24 bytes (general) or 16 (str keys), where
`log2_index_bytes` is `log2_size` below 8, `+1` below 16, `+2` below 32, `+3` above; the shared
empty keys (`Py_EMPTY_KEYS`, never count 1) add nothing; a split dict adds 8 bytes for each slot the
shared keys can hold (`dk_nentries + dk_usable`), and its keys object only when it is their only
owner. And `d.clear()` gives the table back: afterwards `__sizeof__` is the type's size, except for
a dict whose values are embedded in its object, which keeps its size. Source: `dict.__sizeof__`
docstring ("Return the size of the dict in memory, in bytes"), the comment at :5096-5097 ("If the
dictionary is split, the keys portion is accounted-for in the type object"). The hypotheses that
the shared keys are never `Py_EMPTY_KEYS` and that `Py_EMPTY_KEYS`'s count is not 1 are type
invariants (:637, :1532-1540). -/
def SizeofSpec : Prop :=
  ∀ (K V : Type) (basicsize : Nat) (r : Int) (mp : PyDict K V),
    dictSizeofImpl315 basicsize r mp = .ok (dictSizeOf315 basicsize r mp : Int) ∧
    (∀ k, mp.body = .combined k → ¬ k.isEmpty → r = 1 →
      dictSizeOf315 basicsize r mp = basicsize + 32 + 2 ^ log2IndexBytes k.log2Size +
        usableFraction (2 ^ k.log2Size) * (if k.kind == .general then 24 else 16)) ∧
    (∀ k, mp.body = .combined k → k.isEmpty → r ≠ 1 → dictSizeOf315 basicsize r mp = basicsize) ∧
    (∀ k v, mp.body = .split k v → r ≠ 1 →
      dictSizeOf315 basicsize r mp = basicsize + (k.nentries + k.usable).toNat * 8) ∧
    (∀ k v, mp.body = .split k v → r = 1 →
      dictSizeOf315 basicsize r mp = basicsize + (k.nentries + k.usable).toNat * 8 + pyDictKeysSize k) ∧
    (∀ r', r' ≠ 1 → (∀ k v, mp.body = .split k v → ¬ k.isEmpty ∧ v.embedded = false) →
      dictSizeOf315 basicsize r' (dictClear mp) = basicsize) ∧
    (∀ k v, mp.body = .split k v → v.embedded = true → ¬ k.isEmpty →
      dictSizeOf315 basicsize r (dictClear mp) = dictSizeOf315 basicsize r mp)

theorem sizeofSpec_proven : SizeofSpec := by
  intro K V basicsize r mp
  refine ⟨rfl, fun k hb he hr => ?_, fun k hb he hr => ?_, fun k v hb hr => ?_, fun k v hb hr => ?_,
    fun r' hr' hs => ?_, fun k v hb hv hne => ?_⟩
  · subst hr
    simp only [dictSizeOf315, dictSizeOfLockHeld315, hb, if_true, bodyKeysSize, pyDictKeysSize]
    simp only [Bool.false_eq_true, he, if_false, Keys.size]
    omega
  · simp [dictSizeOf315, dictSizeOfLockHeld315, hb, hr]
  · simp [dictSizeOf315, dictSizeOfLockHeld315, hb, hr, sharedKeysUsableSize, Keys.nentries]
  · subst hr
    simp [dictSizeOf315, dictSizeOfLockHeld315, hb, sharedKeysUsableSize, Keys.nentries, bodyKeysSize]
  · cases hb : mp.body with
    | combined k =>
      simp only [dictClear, hb]
      split
      · simp [dictSizeOf315, dictSizeOfLockHeld315, hb, hr']
      · simp [dictSizeOf315, dictSizeOfLockHeld315, hr']
    | split k v =>
      obtain ⟨hk, hv⟩ := hs k v hb
      have hk' : (k.log2Size == 0) = false := by simpa [Keys.isEmpty] using hk
      simp [dictClear, hb, Body.isEmptyKeys, Body.log2Size, hk', hv, dictSizeOf315,
        dictSizeOfLockHeld315, hr']
  · have hk' : (k.log2Size == 0) = false := by simpa [Keys.isEmpty] using hne
    simp [dictClear, hb, Body.isEmptyKeys, Body.log2Size, hk', hv, dictSizeOf315,
      dictSizeOfLockHeld315, sharedKeysUsableSize, bodyKeysSize]

end PyLean.DictSet
