import PyLean.CoreLibs.EnumDC.DcMakeDiff
import PyLean.CoreLibs.EnumDC.DcMakeProps
import PyLean.CoreLibs.EnumDC.DcMakeStr

/-! Concrete runs of `makeDataclassS` (`make_dataclass`, Lib/dataclasses.py:1649-1773) over the universe of
`DcMakeDiff.lean` (whose `dm_make` difftest compares it with CPython 3.15.2), each checked on 3.15.2 with the same
case. Each fixes one outcome that a wrong implementation gets differently:
- `defaults[name] = spec` (:1695) runs before the name checks: a 3-tuple whose name is a list is the dict's
  unhashable-key `TypeError`, not "Field names must be valid identifiers" (checks first gives the latter);
- `len(item)` is called again for the comparison with 3 (:1693): an object whose length is `1` and then `3` is a
  3-tuple spec (a single `len` call gives "Invalid field");
- `value_blocked` is cleared only after the decorator returned (:1772): the class's `__annotate__` called with VALUE
  afterwards gives `typing.Any` when the decorator returned, and `NotImplementedError` when it raised (clearing before
  the call, or never, gets one of the two wrong);
- the `__module__` chain (:1755-1764): an `AttributeError` subclass from `sys._getframemodulename` then a `ValueError`
  from `sys._getframe` leaves `__module__` as `type()` set it (`'types'`); a `ValueError` from
  `sys._getframemodulename` goes out (an `except Exception` swallows it); a false result becomes `'__main__'`;
- `name in seen` (:1703) compares by hash and `__eq__`: two always-equal `str` subclass names of equal hash are a
  duplicate after exactly seven logged calls (four hashes for the first name, two for the second, one `__eq__`);
- the identifier check comes before the keyword check (:1699-1702): a `str` subclass whose `isidentifier` is false
  logs that call (a keyword check first refuses `'class'` without calling it);
- `seen` is a set (Objects/setobject.c:138-166: the stored hash before identity): the same instance of a `str`
  subclass whose hash is a counter (1, 2, ...) given twice is not a duplicate (`name in seen` probes slot 5, the instance
  sits in slot 2 with hash 2), so the class is made with both names, eight hashes logged (a lookup that tests identity
  first, whatever the stored hash, refuses it as a duplicate);
- `name in seen` runs `stored == key` on an equal stored hash: two instances of hash 7 whose `__eq__` raises
  `ValueError` give that `ValueError` after seven logged calls (a set that does not call `__eq__`, matching on the hash
  or on identity alone, makes the class);
- `annotations` and `defaults` are dicts (Objects/dictobject.c:1182-1207: identity before the stored hash): the same
  instance whose hash is `8n + 3` (slot 3 of a small table whatever `n`) given twice is one key of `annotations` (the
  class's `__annotate__` gives one item) and, given twice in 3-tuples, one key of `defaults`, the later default kept
  (`'a': 2` in the namespace); a dict that compares the stored hash first keeps two keys in each;
- the membership tests retry a `set` key whose hash failed (Objects/setobject.c:2549-2562, :2609-2619): a `set`
  subclass claiming `str` as `__class__`, after an always-equal `str` subclass whose hash is `hash(frozenset())`, is
  "Field name duplicated" (a test with no retry, or one deciding "is a set" by `__class__`, gives the set-element
  `TypeError`); the retried hash is `frozenset_hash_impl` of the table as the failed `__hash__` left it (a `__hash__`
  adding `100 + len(self)` twice matches `hash(frozenset({100, 101}))`; the table before the call does not);
- `set.add` has no retry (:601-610): that set alone passes both membership tests and then `seen.add` gives
  `cannot use 'enumdc_DmS' as a set element (unhashable type: 'enumdc_DmS')` (a retrying add reaches `annotations`,
  the dict-key `TypeError`); one whose `__hash__` raises a `TypeError` subclass gives that exception as it is, after
  three hashes (`set_unhashable_type` replaces only an exact `TypeError`);
- the retry is for a real `set` (`PySet_Check`): a `str` subclass claiming `set` as `__class__`, whose hash raises
  `TypeError('n')`, gives `cannot use 'enumdc_DmN' as a set element (n)` at `keyword.iskeyword`. -/

namespace PyLean.CoreLibs.EnumDC

open PyLean

/-- A run with the stub decorator over `fields`, the other arguments not passed (module only when given). -/
def dmWRun (s : DmS) (fields : MO) (module : Option MO := none) : EStateM.Result PyExc DmS MO :=
  makeDataclassS dmEnv (dmM []) (fun b => .bool b) (.str "C".toList) fields none none {} module (some .deco) s

def dmWExc (r : EStateM.Result PyExc DmS MO) : Option (String × String) :=
  match r with
  | .ok _ _ => none
  | .error e _ => some (e.className, e.message)

def dmWCls (r : EStateM.Result PyExc DmS MO) : Option String :=
  match r with
  | .ok _ _ => none
  | .error e _ => some e.className

/-- The class namespace after a run that returned. -/
def dmWNs (r : EStateM.Result PyExc DmS MO) : Option (List (MO × MO)) :=
  match r with
  | .ok _ s => some (mDictGet s s.clsNs)
  | .error _ _ => none

/-- The class's `__annotate__` called with VALUE in the state a run left (as the Python side's `post`). -/
def dmWPost (r : EStateM.Result PyExc DmS MO) : Option (List (MO × MO)) × Option String :=
  let s := match r with | .ok _ s => s | .error _ s => s
  match annotateMethodBody dmEnv (dmM0 []) (mAnnCells s) (.int 1) s with
  | .ok (.dict i) s' => (some (mDictGet s' i), none)
  | .ok _ _ => (none, none)
  | .error e _ => (none, some e.className)

def dmWLogSize (r : EStateM.Result PyExc DmS MO) : Nat :=
  match r with
  | .ok _ s => s.log.size
  | .error _ s => s.log.size

/-- `fields` an exact list of the given items (held as sequence `0`), the other sequences after it. -/
def dmWSt (items : List MO) (more : List (List MO) := []) : DmS :=
  { seqs := (items :: more).toArray, callermod := "M" }

/-- `[([], int, 1)]`: the hash of `[]` for `defaults` is the first failure. -/
theorem dmW_defaultsFirst :
    dmWExc (dmWRun (dmWSt [.tup 1] [[.lst 2, .typ "int", .int 1], []]) (.lst 0)) =
      some ("TypeError", "cannot use 'list' as a dict key (unhashable type: 'list')") := by decide +kernel

/-- An object of lengths `1` then `3` iterating `('a', int, field(default=1))`: a 3-tuple spec. -/
theorem dmW_lenTwice :
    dmWNs (dmWRun { dmWSt [.w 0] with wlens := #[[1, 3]], wk := #[0], witems := #[[.str "a".toList, .typ "int", .fld 1]] }
      (.lst 0)) =
      some [(.str "a".toList, .fld 1), (.str "__module__".toList, .str "M".toList)] := by decide +kernel

/-- The decorator raised: VALUE stays blocked. -/
theorem dmW_blockedAfterRaise :
    dmWPost (dmWRun { dmWSt [.str "a".toList] with mode := "raise" } (.lst 0)) = (none, some "NotImplementedError") := by
  decide +kernel

/-- The decorator returned: VALUE gives `typing.Any`. -/
theorem dmW_unblockedAfterReturn :
    dmWPost (dmWRun (dmWSt [.str "a".toList]) (.lst 0)) = (some [(.str "a".toList, .anyT)], none) := by decide +kernel

/-- `AttributeError` subclass, then `ValueError`: `__module__` is left as `type()` set it. -/
theorem dmW_moduleLeft :
    dmWNs (dmWRun { dmWSt [] with gfm := "aes", gf := "ve" } (.lst 0)) =
      some [(.str "__module__".toList, .str "types".toList)] := by decide +kernel

/-- A `ValueError` from `sys._getframemodulename` goes out. -/
theorem dmW_moduleValueError :
    dmWExc (dmWRun { dmWSt [] with gfm := "ve" } (.lst 0)) = some ("ValueError", "gv") := by decide +kernel

/-- A false module name becomes `'__main__'`. -/
theorem dmW_moduleFalse :
    dmWNs (dmWRun { dmWSt [] with gfm := "zero" } (.lst 0)) =
      some [(.str "__module__".toList, .str "__main__".toList)] := by decide +kernel

/-- Two always-equal names of hash `7`: a duplicate, after seven logged calls. -/
theorem dmW_eqDuplicate :
    let r := dmWRun (dmWSt [.sub "E" "a".toList 0, .str "c".toList, .sub "E" "x".toList 1]) (.lst 0)
    dmWCls r = some "TypeError" ∧ dmWLogSize r = 7 := by decide +kernel

/-- `isidentifier` is asked before the keyword check. -/
theorem dmW_identFirst :
    let r := dmWRun (dmWSt [.sub "I" "class".toList 0]) (.lst 0)
    dmWCls r = some "TypeError" ∧ dmWLogSize r = 1 := by decide +kernel

/-- The same instance, hash a counter, twice: not a duplicate for the set; both names reach the class. -/
theorem dmW_setHashFirst :
    let r := dmWRun (dmWSt [.sub "K" "a".toList 0, .sub "K" "a".toList 0]) (.lst 0)
    dmWExc r = none ∧ dmWLogSize r = 9 ∧
      (dmWPost r).1 = some [(.sub "K" "a".toList 0, .anyT), (.sub "K" "a".toList 0, .anyT)] := by decide +kernel

/-- Two instances of hash 7 whose `__eq__` raises: the set calls it. -/
theorem dmW_setCallsEq :
    let r := dmWRun (dmWSt [.sub "Q" "a".toList 0, .sub "Q" "b".toList 1]) (.lst 0)
    dmWExc r = some ("ValueError", "eq") ∧ dmWLogSize r = 7 := by decide +kernel

/-- The same instance, hash `8n + 3`, twice: one key of `annotations` (found by identity at slot 3). -/
theorem dmW_dictIdentityFirst :
    let r := dmWRun (dmWSt [.sub "C" "a".toList 0, .sub "C" "a".toList 0]) (.lst 0)
    dmWExc r = none ∧ dmWLogSize r = 9 ∧ (dmWPost r).1 = some [(.sub "C" "a".toList 0, .anyT)] := by decide +kernel

/-- The same instance, hash `8n + 3`, in two 3-tuples: one key of `defaults`, the later default kept. -/
theorem dmW_defaultsIdentityFirst :
    let r := dmWRun (dmWSt [.tup 1, .tup 2] [[.sub "C" "a".toList 0, .typ "int", .int 1],
      [.sub "C" "a".toList 0, .typ "int", .int 2]]) (.lst 0)
    dmWNs r = some [(.sub "C" "a".toList 0, .int 2), (.str "__module__".toList, .str "M".toList)] ∧
      (dmWPost r).1 = some [(.sub "C" "a".toList 0, .typ "int")] := by decide +kernel

/-- An always-equal name of hash `hash(frozenset())`, then an empty `set` claiming `str`: a duplicate, by the retry. -/
theorem dmW_setRetryDup :
    let r := dmWRun { dmWSt [.tsub "a".toList 133146708735736 0, .sset "S" 0] with ssets := #[[]] } (.lst 0)
    dmWExc r = some ("TypeError", "Field name duplicated: <S>") ∧ dmWLogSize r = 6 := by decide +kernel

/-- The `__hash__` that adds `100 + len(self)` then raises: the retry reads the table it left. -/
theorem dmW_setRetryMut :
    let r := dmWRun { dmWSt [.tsub "a".toList (-231128216305225560) 0, .sset "SM" 0] with ssets := #[[]] } (.lst 0)
    dmWExc r = some ("TypeError", "Field name duplicated: <SM>") ∧ dmWLogSize r = 8 := by decide +kernel

/-- The `set` alone: `seen.add` has no retry. -/
theorem dmW_setAddNoRetry :
    dmWExc (dmWRun { dmWSt [.sset "S" 0] with ssets := #[[]] } (.lst 0)) =
      some ("TypeError", "cannot use 'enumdc_DmS' as a set element (unhashable type: 'enumdc_DmS')") := by
  decide +kernel

/-- A `TypeError` subclass from the hash: retried twice, then raised as it is by `seen.add`. -/
theorem dmW_setRetrySubclass :
    let r := dmWRun { dmWSt [.sset "SH" 0] with ssets := #[[]] } (.lst 0)
    dmWExc r = some ("enumdc_DmTE", "sh") ∧ dmWLogSize r = 4 := by decide +kernel

/-- A `str` subclass claiming `set` as `__class__`: no retry. -/
theorem dmW_classNotSet :
    dmWExc (dmWRun (dmWSt [.nsub "a".toList 0]) (.lst 0)) =
      some ("TypeError", "cannot use 'enumdc_DmN' as a set element (n)") := by decide +kernel

/-- The concrete runs above, together. -/
def MakeDataclassWitness : Prop :=
  dmWExc (dmWRun (dmWSt [.tup 1] [[.lst 2, .typ "int", .int 1], []]) (.lst 0)) =
      some ("TypeError", "cannot use 'list' as a dict key (unhashable type: 'list')") ∧
  dmWNs (dmWRun { dmWSt [.w 0] with wlens := #[[1, 3]], wk := #[0], witems := #[[.str "a".toList, .typ "int", .fld 1]] }
      (.lst 0)) = some [(.str "a".toList, .fld 1), (.str "__module__".toList, .str "M".toList)] ∧
  dmWPost (dmWRun { dmWSt [.str "a".toList] with mode := "raise" } (.lst 0)) = (none, some "NotImplementedError") ∧
  dmWPost (dmWRun (dmWSt [.str "a".toList]) (.lst 0)) = (some [(.str "a".toList, .anyT)], none) ∧
  dmWNs (dmWRun { dmWSt [] with gfm := "aes", gf := "ve" } (.lst 0)) = some [(.str "__module__".toList, .str "types".toList)] ∧
  dmWExc (dmWRun { dmWSt [] with gfm := "ve" } (.lst 0)) = some ("ValueError", "gv") ∧
  dmWNs (dmWRun { dmWSt [] with gfm := "zero" } (.lst 0)) = some [(.str "__module__".toList, .str "__main__".toList)] ∧
  (let r := dmWRun (dmWSt [.sub "E" "a".toList 0, .str "c".toList, .sub "E" "x".toList 1]) (.lst 0)
   dmWCls r = some "TypeError" ∧ dmWLogSize r = 7) ∧
  (let r := dmWRun (dmWSt [.sub "I" "class".toList 0]) (.lst 0)
   dmWCls r = some "TypeError" ∧ dmWLogSize r = 1) ∧
  (let r := dmWRun (dmWSt [.sub "K" "a".toList 0, .sub "K" "a".toList 0]) (.lst 0)
   dmWExc r = none ∧ dmWLogSize r = 9 ∧
     (dmWPost r).1 = some [(.sub "K" "a".toList 0, .anyT), (.sub "K" "a".toList 0, .anyT)]) ∧
  (let r := dmWRun (dmWSt [.sub "Q" "a".toList 0, .sub "Q" "b".toList 1]) (.lst 0)
   dmWExc r = some ("ValueError", "eq") ∧ dmWLogSize r = 7) ∧
  (let r := dmWRun (dmWSt [.sub "C" "a".toList 0, .sub "C" "a".toList 0]) (.lst 0)
   dmWExc r = none ∧ dmWLogSize r = 9 ∧ (dmWPost r).1 = some [(.sub "C" "a".toList 0, .anyT)]) ∧
  (let r := dmWRun (dmWSt [.tup 1, .tup 2] [[.sub "C" "a".toList 0, .typ "int", .int 1],
      [.sub "C" "a".toList 0, .typ "int", .int 2]]) (.lst 0)
   dmWNs r = some [(.sub "C" "a".toList 0, .int 2), (.str "__module__".toList, .str "M".toList)] ∧
     (dmWPost r).1 = some [(.sub "C" "a".toList 0, .typ "int")]) ∧
  (let r := dmWRun { dmWSt [.tsub "a".toList 133146708735736 0, .sset "S" 0] with ssets := #[[]] } (.lst 0)
   dmWExc r = some ("TypeError", "Field name duplicated: <S>") ∧ dmWLogSize r = 6) ∧
  (let r := dmWRun { dmWSt [.tsub "a".toList (-231128216305225560) 0, .sset "SM" 0] with ssets := #[[]] } (.lst 0)
   dmWExc r = some ("TypeError", "Field name duplicated: <SM>") ∧ dmWLogSize r = 8) ∧
  dmWExc (dmWRun { dmWSt [.sset "S" 0] with ssets := #[[]] } (.lst 0)) =
    some ("TypeError", "cannot use 'enumdc_DmS' as a set element (unhashable type: 'enumdc_DmS')") ∧
  (let r := dmWRun { dmWSt [.sset "SH" 0] with ssets := #[[]] } (.lst 0)
   dmWExc r = some ("enumdc_DmTE", "sh") ∧ dmWLogSize r = 4) ∧
  dmWExc (dmWRun (dmWSt [.nsub "a".toList 0]) (.lst 0)) =
    some ("TypeError", "cannot use 'enumdc_DmN' as a set element (n)")

theorem makeDataclassWitness_proven : MakeDataclassWitness :=
  ⟨dmW_defaultsFirst, dmW_lenTwice, dmW_blockedAfterRaise, dmW_unblockedAfterReturn, dmW_moduleLeft,
   dmW_moduleValueError, dmW_moduleFalse, dmW_eqDuplicate, dmW_identFirst, dmW_setHashFirst, dmW_setCallsEq,
   dmW_dictIdentityFirst, dmW_defaultsIdentityFirst, dmW_setRetryDup, dmW_setRetryMut, dmW_setAddNoRetry,
   dmW_setRetrySubclass, dmW_classNotSet⟩

def MakeDataclassExactAll : Prop := ∀ (σ O : Type), @MakeDataclassExact σ O
theorem makeDataclassExactAll_proven : MakeDataclassExactAll := fun σ O => @makeDataclassExact_proven σ O

/-- The `make_dataclass` row: every outcome of the body and of each phase (`MakeDataclassExact`), the loop over exact
`str`s decided by `strFieldsSpec` (`MakeStrFields`), and the concrete runs. -/
def MakeDataclassRow : Prop := MakeDataclassExactAll ∧ MakeStrFieldsAll ∧ MakeDataclassWitness
theorem makeDataclassRow_proven : MakeDataclassRow :=
  ⟨makeDataclassExactAll_proven, makeStrFieldsAll_proven, makeDataclassWitness_proven⟩

end PyLean.CoreLibs.EnumDC
