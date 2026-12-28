import PyLean.Registry
import PyLean.DictSet.Diff
import PyLean.DictSet.Props4
import PyLean.DictSet.Failure
import PyLean.DictSet.Readers
import PyLean.DictSet.Mutation
import PyLean.DictSet.Merge
import PyLean.DictSet.Split
import PyLean.DictSet.Reentrant
import PyLean.DictSet.SetProps
import PyLean.DictSet.SetRefine
import PyLean.DictSet.Findings
import PyLean.DictSet.Body
import PyLean.DictSet.Iter
import PyLean.DictSet.SetHash
import PyLean.DictSet.SetBranches
import PyLean.DictSet.SetHooks
import PyLean.DictSet.SetInterIter
import PyLean.DictSet.Copy315
import PyLean.DictSet.Eq315
import PyLean.DictSet.Repr315
import PyLean.DictSet.FromKeys315
import PyLean.DictSet.Update315
import PyLean.DictSet.Iter315
import PyLean.DictSet.Geometry315
import PyLean.DictSet.Views315
import PyLean.DictSet.ViewOps315Props
import PyLean.DictSet.Watch315
import PyLean.DictSet.Sizeof315
import PyLean.DictSet.Readers315
import PyLean.DictSet.LookupIndex315
import PyLean.DictSet.Init315
import PyLean.DictSet.Getnewargs315
import PyLean.DictSet.Reduce315
import PyLean.DictSet.StrKeys315
import PyLean.DictSet.GetItemString315
import PyLean.DictSet.DelItemIf315
import PyLean.DictSet.StringApi315
import PyLean.DictSet.KnownHash315
import PyLean.DictSet.Api315
import PyLean.DictSet.Managed315Props
import PyLean.DictSet.NewDict315
import PyLean.DictSet.ViewNew315
import PyLean.DictSet.KeysLookup315
import PyLean.DictSet.SetBodies315
import PyLean.DictSet.OdObjWrong
import PyLean.DictSet.OdTableWrong
import PyLean.DictSet.OdRestWrong
import PyLean.DictSet.OdOrder.Wrong
import PyLean.DictSet.MendSet

/-!
`Objects/dictobject.c`, `Objects/setobject.c`, `Objects/odictobject.c`, CPython 3.15.2.

The dict table is modelled generically: keys are any type with a `Proto`, and the table theorems
hold for every protocol that keeps the `__hash__`/`__eq__` contract (`Honest`). The difftest
instantiates the same definitions with ints, strs, floats, NaNs, str subclasses, objects with a
chosen hash, and objects whose `__eq__` raises or mutates the container.
-/

namespace PyLean.DictSet

open PyLean.Registry

def entries : List Entry := [
  { id := "dict-lcg-full-period", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "For all n, x, y, repeating j -> 5*j + 1 from x reaches y mod 2**n within 2**n steps."
    source := "dictobject.c:363-365, cited there as folklore", status := .proven
    prop := ``LcgFullPeriod, thm := some ``lcgFullPeriod_proven
    notes := "Proved from scratch, without Mathlib: 2**n steps add 2**n times an odd number." },
  { id := "dict-probe-reaches-all", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "For every table of 2**n slots, every 64-bit hash and every slot s, the probe sequence reaches s within 2**n + 13 steps."
    source := "dictobject.c:394-398", status := .proven
    prop := ``ProbeReachesAll, thm := some ``probeReachesAll_proven },
  { id := "dict-usable-fraction", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "0 < USABLE_FRACTION(n) < n for every n >= 2."
    source := "dictobject.c:575-576", status := .proven
    prop := ``UsableFractionBounds, thm := some ``usableFractionBounds_proven },
  { id := "dict-keysize-room", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "calculate_log2_keysize(m) gives a table of at least max(m, 8) slots."
    source := "dictobject.c:583", status := .proven
    prop := ``Log2KeysizeRoom, thm := some ``log2KeysizeRoom_proven },
  { id := "dict-estimate-room", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "estimate_log2_keysize(n) gives a table with room for n entries without resizing."
    source := "dictobject.c:606-610", status := .proven
    prop := ``EstimateRoom, thm := some ``estimateRoom_proven },
  { id := "dict-index-width", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "Every entry index of a table of 2**n slots fits the int8, int16 or int32 slot chosen for n."
    source := "asserts at dictobject.c:551, :555, :564", status := .proven
    prop := ``IndexWidthFits, thm := some ``indexWidthFits_proven },
  { id := "dict-growth-room", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "After a resize to GROWTH_RATE(used), the table has room for at least one more entry."
    source := "dictobject.c:618-628; assert at :1907", status := .proven
    prop := ``GrowthRoom, thm := some ``growthRoom_proven },
  { id := "dict-lookup-found", pyFile := "Objects/dictobject.c",
    pyFns := ["_Py_dict_lookup", "do_lookup", "compare_generic", "compare_unicode_generic", "compare_unicode_unicode", "unicodekeys_lookup_generic", "dictkeys_generic_lookup"]
    statement := "For every key type keeping the hash/eq contract and every well-formed combined table, lookup of a key equal to a live entry's key stops, returns that entry and its value, runs no restart and leaves the dict unchanged."
    source := "invariant: dictobject.c:1312-1326", status := .proven
    prop := ``LookupFound, thm := some ``lookupFound_proven },
  { id := "dict-lookup-missing", pyFile := "Objects/dictobject.c",
    pyFns := ["_Py_dict_lookup", "do_lookup", "compare_generic", "compare_unicode_generic", "compare_unicode_unicode"]
    statement := "For every such key type and table, lookup of a key equal to no live entry stops at an empty slot and returns DKIX_EMPTY. The table always has an empty slot, so the loop terminates at every load the table can reach."
    source := "dictobject.c:156-161, :397-398", status := .proven
    prop := ``LookupMissing, thm := some ``lookupMissing_proven },
  { id := "dict-lookup-assoc", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "Lookup on a well-formed dict returns exactly what the association list holds for that key."
    source := "language: dict maps keys to values", status := .proven
    prop := ``LookupAssoc, thm := some ``lookupAssoc_proven },
  { id := "dict-setitem-refines", pyFile := "Objects/dictobject.c",
    pyFns := ["setitem_take2_lock_held", "setitem_take2_lock_held_known_hash", "insertdict", "replace_value", "insert_to_emptydict", "insert_combined_dict", "find_empty_slot", "is_unusable_slot", "insertion_resize", "build_indices_unicode", "new_keys_object"]
    statement := "d[key] = v on any well-formed combined dict keeps the table well formed and does to the association list what assocSet does, overwrite in place or append, unless the table would need 2**64 slots, when it raises MemoryError and changes nothing."
    source := "language: dicts preserve insertion order; invariant", status := .proven
    prop := ``SetItemRefines, thm := some ``setItemRefines_proven
    notes := "MemoryError is the only failure, and only at log2 size 64: TooBig is calculate_log2_keysize(GROWTH_RATE(d)) >= 64, as dictresize tests it at :2073. Split tables are in dict-split-refines." },
  { id := "dict-insertion-order", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "A key not in the list goes at the end, and every earlier pair stays in place."
    source := "Doc/library/stdtypes.rst: dictionaries preserve insertion order", status := .proven
    prop := ``InsertionOrder, thm := some ``insertionOrder_proven },
  { id := "dict-overwrite-order", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "Updating an existing key does not change the order of keys."
    source := "Doc/library/stdtypes.rst: updating a key does not affect the order", status := .proven
    prop := ``OverwriteKeepsOrder, thm := some ``overwriteKeepsOrder_proven },
  { id := "dict-delitem-refines", pyFile := "Objects/dictobject.c",
    pyFns := ["PyDict_DelItem", "delitem_common", "_PyDict_DelItem_KnownHash_LockHeld", "lookdict_index"]
    statement := "PyDict_DelItem on a well-formed frozendict raises the TypeError of frozendict_does_not_support and changes nothing; on a dict it removes exactly that pair and keeps the table well formed, and a missing key raises KeyError and changes nothing."
    source := "language; invariant: Dummy slots at dictobject.c:78-83", status := .proven
    prop := ``DelItemRefines, thm := some ``delItemRefines_proven },
  { id := "dict-popitem-lifo", pyFile := "Objects/dictobject.c", pyFns := ["dict_popitem_impl"]
    statement := "popitem on a well-formed non-empty dict removes and returns the last pair of the association list, keeping the table well formed; on an empty dict it raises KeyError."
    source := "dict.popitem docstring, dictobject.c:4957-4960", status := .proven
    prop := ``PopitemLifo, thm := some ``popitemLifo_proven },
  { id := "dict-iteration-order", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "A full walk with _PyDict_Next, which is what keys(), values() and items() lists are, yields the live entries in dk_entries order."
    source := "Doc/library/stdtypes.rst: iteration order is insertion order", status := .proven
    prop := ``IterationOrder, thm := some ``iterationOrder_proven },
  { id := "dict-get", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "d.get(key, default) on a well-formed dict is the list lookup or default, and changes nothing."
    source := "dict.get docstring", status := .proven
    prop := ``DictGetSpec, thm := some ``dictGetSpec_proven },
  { id := "dict-model-equals-assoc", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "Over every program of d[k] = v and del d[k] from any well-formed dict, the dict and the association list end equal, unless MemoryError stopped the run."
    source := "task: the model equals an abstract association list", status := .proven
    prop := ``ModelEqualsAssoc, thm := some ``modelEqualsAssoc_proven },
  { id := "dict-read-family", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "Each C API read returns what the association list holds for the key and leaves the dict unchanged."
    source := "Doc/c-api/dict.rst", status := .proven
    prop := ``ReadFamily, thm := some ``readFamily_proven },
  { id := "dict-lookup-no-mutate", pyFile := "Objects/dictobject.c",
    pyFns := ["do_lookup", "compare_generic", "compare_unicode_generic", "dictkeys_generic_lookup",
      "unicodekeys_lookup_generic"]
    statement := "If __eq__ never mutates the dict (a lying comparison that returns arbitrary booleans but leaves the object alone), then _Py_dict_lookup leaves the table byte-identical, whatever it answers, so Chain/WF/DictInv all survive. The only route by which lookup can change the table is a genuinely mutating __eq__."
    source := "dictobject.c:1081-1213; the dk re-read and DKIX_KEY_CHANGED checks at 1142, 1198", status := .proven
    prop := ``InvUnderLyingEq, thm := some ``invUnderLyingEq_proven },
  { id := "dict-readers-faithful", pyFile := "Objects/dictobject.c",
    pyFns := ["PyDict_GetItemRef", "_PyDict_GetItemRef_KnownHash", "PyDict_GetItemWithError", "PyDict_Contains", "_PyDict_Contains_KnownHash", "_PyDict_Subscript", "_PyDict_SubscriptKnownHash", "dict_contains", "dict_get_impl"]
    statement := "For every key protocol, including a hash or __eq__ that raises or mutates the dict, each reader is faithful to _Py_dict_lookup: a raising hash propagates in the state __hash__ left, a raising lookup in the state it left, the lookup runs on the dict as __hash__ left it, a slot with ix >= 0 but no value (a split key this dict lacks) reads as absent and is never dereferenced, and a slot with a value gives that value."
    source := "dictobject.c:2520-2609, 2637, 5234-5292, 3755-3794, 4749-4769; the ix>=0,value==NULL note at 2025-2032", status := .proven
    prop := ``ReadersFaithful, thm := some ``readersFaithful_proven },
  { id := "dict-contains", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "key in d is true exactly when the association list holds the key; the dict is unchanged."
    source := "Doc/library/stdtypes.rst", status := .proven
    prop := ``ContainsSpec, thm := some ``containsSpec_proven },
  { id := "dict-subscript", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "d[key] on an exact dict returns the list's value, or raises KeyError(key) if absent."
    source := "Doc/library/stdtypes.rst", status := .proven
    prop := ``SubscriptSpec, thm := some ``subscriptSpec_proven },
  { id := "dict-pop", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "PyDict_Pop on a well-formed dict removes and returns the list's value, keeping the table well formed; an absent key changes nothing."
    source := "dict.pop docstring", status := .proven
    prop := ``PopSpec, thm := some ``popSpec_proven },
  { id := "dict-clear", pyFile := "Objects/dictobject.c",
    pyFns := ["clear_lock_held"]
    statement := "d.clear() leaves a well-formed empty dict."
    source := "dict.clear docstring", status := .proven
    prop := ``ClearSpec, thm := some ``clearSpec_proven },
  { id := "dict-len", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "ma_used is the length of the association list."
    source := "invariant: _PyDict_CheckConsistency", status := .proven
    prop := ``LenSpec, thm := some ``lenSpec_proven },
  { id := "dict-iter-order", pyFile := "Objects/dictobject.c",
    pyFns := ["dictiter_new", "dict_iter", "dict___reversed___impl",
      "dictiter_iternextkey_lock_held", "dictiter_iternextkey",
      "dictiter_iternextvalue_lock_held", "dictiter_iternextvalue",
      "dictiter_iternextitem_lock_held", "dictiter_iternextitem",
      "dictreviter_iter_lock_held", "dictreviter_iternext", "get_index_from_order"]
    statement := "On a well-formed dict of either table form (a split table read through its insertion-order array, get_index_from_order), a new forward key, value or item iterator lists the association list in order and a reverse one lists it reversed, whatever deletions left holes in the table; each flavour hands back what it says."
    source := "Doc/library/stdtypes.rst: iteration order; dictobject.c:5575-5614", status := .proven
    prop := ``DictIterOrder, thm := some ``dictIterOrder_proven
    notes := "ma_used < 2**63 is derived from the table invariants, not assumed." },
  { id := "dict-iter-failure", pyFile := "Objects/dictobject.c",
    pyFns := ["dictiter_iternextkey_lock_held", "dictiter_iternextvalue_lock_held",
      "dictiter_iternextitem_lock_held", "dictreviter_iter_lock_held"]
    statement := "For any iterator state and any dict: an exhausted iterator stays exhausted; a changed size raises and stays raised; and an iterator of either direction that finds an entry when its count is spent raises and dies, in either table form, and otherwise hands the entry back."
    source := "dictobject.c:5681-5686, :5722-5726, :6225-6230", status := .proven
    prop := ``DictIterFailure, thm := some ``dictIterFailure_proven
    notes := "The reverse test is the one 3.14.7 lacked (gh-158254); dict-reviter-len is what it gives." },
  { id := "dict-pop-default", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "d.pop(key[, default]) returns and removes the list's value; if absent it returns default, or raises KeyError(key) when there is none, changing nothing."
    source := "dict.pop docstring, dictobject.c:4940-4943", status := .proven
    prop := ``PopDefaultSpec, thm := some ``popDefaultSpec_proven },
  { id := "dict-ass-sub", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_StoreSubscript"]
    statement := "mp_ass_subscript deletes when the value is NULL and sets otherwise."
    source := "dictobject.c:3796-3803", status := .proven
    prop := ``AssSubDispatch, thm := some ``assSubDispatch_proven },
  { id := "dict-new-empty", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "A new dict is well formed and holds nothing."
    source := "invariant", status := .proven
    prop := ``NewDictEmpty, thm := some ``newDictEmpty_proven },
  { id := "dict-split-refines", pyFile := "Objects/dictobject.c",
    pyFns := ["_Py_dict_lookup", "dictresize", "insertdict", "insert_split_key", "_PyDict_InsertSplitValue", "replace_value",
      "delitem_common", "delete_index_from_values", "dict_popitem_impl", "clear_lock_held",
      "clear_embedded_values"]
    statement := "On a well-formed split dict, for a key of any kind: the lookup agrees with the list, in which a shared key with no value is absent; d[key] = v keeps the table well formed, split or combined, and does what assocSet does, up to the object of a key equal to a shared one, unless the table would need 2**64 slots; del, popitem and clear do what the list does; a full iteration gives the list in insertion order."
    source := "task: the model equals an abstract association list; dictobject.c:1327-1391, 1911-1963, 2000-2049, 2155-2305, 2864-2923, 3065-3124, 4963-5045", status := .proven
    prop := ``SplitRefines, thm := some ``splitRefines_proven
    notes := "The combined half of these rows is in dict-lookup-*, dict-setitem-refines, dict-delitem-refines, dict-popitem-lifo and dict-clear; their failure paths are in dict-lookup-control and dict-insert-failure." },
  { id := "dict-split-fresh", pyFile := "Objects/dictobject.c", pyFns := ["new_dict_with_shared_keys"]
    statement := "new_dict_with_shared_keys on any well-formed shared keys gives a well-formed split dict of no items, with shared_keys_usable_size value slots all NULL; and the keys a class builds from any attribute list are such keys, so dict-split-refines is not vacuous."
    source := "dictobject.c:971-984, :7232-7258", status := .proven
    prop := ``SplitFresh, thm := some ``splitFresh_proven },
  { id := "dict-split-del-keeps-key", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "del d[key] on a split dict leaves the key in the shared keys with no value in this dict: the state dict.setdefault fails on is reached by ordinary operations and satisfies the invariant."
    source := "dictobject.c:2894-2899", status := .proven
    prop := ``SplitDelKeepsKey, thm := some ``splitDelKeepsKey_proven },
  { id := "dict-lookup-control", pyFile := "Objects/dictobject.c", pyFns := ["_Py_dict_lookup"]
    statement := "After the scan of _Py_dict_lookup, in every dispatch branch and for every key protocol: an exception is the result, in the state __eq__ left, and DKIX_KEY_CHANGED restarts on that state."
    source := "dictobject.c:1341-1381", status := .proven
    prop := ``LookupControl, thm := some ``lookupControl_proven },
  { id := "dict-insert-failure", pyFile := "Objects/dictobject.c", pyFns := ["insertdict", "dictresize"]
    statement := "If the lookup in insertdict raises, the exception is the result; dictresize refuses a size of 64 bits or more with MemoryError and changes nothing."
    source := "dictobject.c:2019-2023, 2045-2048, 2155-2305", status := .proven
    prop := ``InsertFailure, thm := some ``insertFailure_proven },
  { id := "dict-lookup-index-valid", pyFile := "Objects/dictobject.c",
    pyFns := ["_Py_dict_lookup", "do_lookup", "compare_generic", "compare_unicode_generic"]
    statement := "For every key protocol, including an __eq__ that lies, raises or changes the dict in any way, an index _Py_dict_lookup reports is one the table has when it returns."
    source := "dictobject.c:1142, 1198: dk == mp->ma_keys && ep->me_key == startkey", status := .proven
    prop := ``LookupIndexValid, thm := some ``lookupIndexValid_proven },
  { id := "dict-struct-survives", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "If every comparison keeps the chains and counts of a combined table, whatever it answers and whether or not it raises, then _Py_dict_lookup, insertdict and _PyDict_DelItem_KnownHash keep them, on all their outcomes. Key uniqueness is not claimed: a lying __eq__ can break it."
    source := "invariant: _PyDict_CheckConsistency", status := .proven
    prop := ``StructSurvives, thm := some ``structSurvives_proven
    notes := "Combined tables only; the split case is not proved." },
  { id := "dict-struct-hyp-met", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "An __eq__ that clears the dict it is probing meets the hypothesis of dict-struct-survives."
    source := "dictobject.c:3080-3124", status := .proven
    prop := ``StructHypMet, thm := some ``structHypMet_proven },
  { id := "dict-merge-guard", pyFile := "Objects/dictobject.c", pyFns := ["dict_dict_merge"]
    statement := "For every key protocol and every override: an error from the loop body is raised as it stands, even if the source changed; otherwise a changed number of items in the source raises RuntimeError('dict mutated during update'), in the state the callback left; otherwise the loop goes on from the source as it now stands."
    source := "dictobject.c:4223-4254", status := .proven
    prop := ``MergeGuard, thm := some ``mergeGuard_proven },
  { id := "dict-merge-quiet", pyFile := "Objects/dictobject.c", pyFns := ["dict_dict_merge"]
    statement := "If no callback touches the source, then whatever __eq__ answers or does to the receiver, the merge loop runs over the items the source had at the start and the size test never fires."
    source := "dictobject.c:4218-4254", status := .proven
    prop := ``MergeQuiet, thm := some ``mergeQuiet_proven },
  { id := "dict-merge-guard-reachable", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "A key whose __eq__ clears the source makes d.update(source) raise RuntimeError('dict mutated during update')."
    source := "dictobject.c:4249-4253; the test reproduces it on CPython", status := .proven
    prop := ``MergeGuardReachable, thm := some ``mergeGuardReachable_proven },
  { id := "dict-merge-same-size-unseen", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "A callback that replaces an item of the source and keeps the count is not seen: the merge succeeds, and a key the source held at the start is missing from the receiver."
    source := "dictobject.c:4249 compares only ma_used; checked on 3.15.2 and main", status := .proven
    prop := ``MergeSameSizeUnseen, thm := some ``mergeSameSizeUnseen_proven
    notes := "Behaviour on record, not a bug report: the forward dict iterator goes on past the same change." },
  { id := "dict-merge-empty-target", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "On an empty receiver every override value behaves as override == 1."
    source := "dictobject.c:4178-4183", status := .proven
    prop := ``MergeEmptyTarget, thm := some ``mergeEmptyTarget_proven },
  { id := "dict-merge-generic", pyFile := "Objects/dictobject.c", pyFns := ["dict_merge", "dict_merge_api"]
    statement := "dict_merge takes the fast route exactly for a dict whose tp_iter is dict_iter. On the slow route, for every key protocol and a keys() and __getitem__ that may raise or change the receiver: keys() failing, PyObject_GetIter failing or a PyIter_Next that raises is the result, and each key is the next PyIter_Next on the state the previous turn left, so a keys list that a callback grows is read as it now is; a failed entry test raises at once; override 1 never tests membership; on a present key override 0 skips __getitem__ and override 2 raises KeyError; on an absent key, or with override 1, __getitem__ runs first and the store sees what it left."
    source := "dictobject.c:4258-4354, :4356-4377", status := .proven
    prop := ``MergeGeneric, thm := some ``mergeGeneric_proven },
  { id := "dict-merge-seq2-order", pyFile := "Objects/dictobject.c", pyFns := ["merge_from_seq2_lock_held"]
    statement := "For an iterator that may raise or change the receiver at any step: PyObject_GetIter failing or an empty iterator ends it; a raising step or a bad element stops the loop with what earlier elements did still in place, and an exception from PySequence_Fast that matches TypeError, the class or a subclass, gets the note naming the element, no other; a pair is stored, always if override is true and only if absent otherwise, and the loop goes on from the state the store left."
    source := "dictobject.c:4064-4126", status := .proven
    prop := ``Seq2Order, thm := some ``seq2Order_proven },
  { id := "dict-merge-refines", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "d.update(other) on well-formed distinct dicts is the fold of d[k] = v over other's items in order, whichever path runs: the clone into an empty dict, the single resize, or plain insertion. MemoryError is the only failure."
    source := "dict.update docstring", status := .proven
    prop := ``DictMergeRefines, thm := some ``dictMergeRefines_proven
    notes := "override == 1; the override 0 and 2 branches are not covered by this statement." },
  { id := "dict-merge-self", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "d.update(d) does nothing."
    source := "comment at dictobject.c:4176", status := .proven
    prop := ``DictMergeSelf, thm := some ``dictMergeSelf_proven },
  { id := "dict-merge-mapping", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "With a mapping argument whose __getitem__ succeeds, update is d[k] = E[k] for k in E.keys(), in order."
    source := "dict.update docstring, dictobject.c:5205", status := .proven
    prop := ``MergeMappingRefines, thm := some ``mergeMappingRefines_proven },
  { id := "dict-merge-seq2", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "With an iterable of pairs, update is d[k] = v for each pair, in order."
    source := "dict.update docstring, dictobject.c:5206", status := .proven
    prop := ``MergeSeq2Refines, thm := some ``mergeSeq2Refines_proven
    notes := "override == 1 and well-formed pairs. The error messages for bad elements are checked by the difftest, not stated here." },
  { id := "dict-update-arg-routes", pyFile := "Objects/dictobject.c", pyFns := ["dict_update_arg"]
    statement := "dict_update_arg sends an exact dict to dict_merge at once, an object with keys to dict_merge, and one without to the sequence route; a failed keys lookup is the result."
    source := "dict.update docstring, dictobject.c:3992-4009", status := .proven
    prop := ``UpdateArgRoutes, thm := some ``updateArgRoutes_proven },
  { id := "dict-cstring-wrappers", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "The C-string entry points build the key, raise if that fails with the dict untouched, and otherwise behave as the key operation."
    source := "Doc/c-api/dict.rst", status := .proven
    prop := ``CKeyWrappers, thm := some ``cKeyWrappers_proven
    notes := "One model, withCKey, stands for all of them: their bodies differ only in which key operation they call. PyDict_SetItemString also interns the key, which has no effect on the dict's contents." },
  { id := "set-table-refines", pyFile := "Objects/setobject.c",
    pyFns := ["set_lookkey", "set_do_lookup", "set_compare_entry_lock_held", "set_compare_frozenset", "set_add_entry_takeref", "set_table_resize", "set_contains_entry",
      "set_discard_entry", "set_add_key", "set_contains_key", "set_discard_key"]
    statement := "From an empty set, a run of add and discard leaves a well-formed table that holds what the abstract list holds, up to order, and `in` answers as the list does; or it stops with MemoryError, and then some set of no more keys than the run has steps needed a table PyMem_NEW refuses."
    source := "language: set semantics", status := .proven
    prop := ``SetTableRefines, thm := some ``setTableRefines_proven
    notes := "The one failure is the refusal of PyMem_NEW at setobject.c:527, about 2**58 slots; an allocator that gives up earlier is not modelled." },
  { id := "set-pop", pyFile := "Objects/setobject.c", pyFns := ["set_pop_impl"]
    statement := "s.pop() raises KeyError on an empty set; otherwise exactly one entry leaves and the table stays well formed, wherever the finger stood."
    source := "set.pop docstring; setobject.c:910-934", status := .proven
    prop := ``SetPopSpec, thm := some ``setPopSpec_proven },
  { id := "set-clear", pyFile := "Objects/setobject.c", pyFns := ["set_clear_internal", "set_empty_to_minsize"]
    statement := "Clearing keeps the table well formed and empties it."
    source := "set.clear docstring; setobject.c:633-694", status := .proven
    prop := ``SetClearSpec, thm := some ``setClearSpec_proven },
  { id := "set-iter-order", pyFile := "Objects/setobject.c", pyFns := ["set_next"]
    statement := "An iterator over a set that does not change yields its keys, in table order, each once."
    source := "setobject.c:709-731, 1095-1136", status := .proven
    prop := ``SetIterOrder, thm := some ``setIterOrder_proven },
  { id := "set-probe-failure", pyFile := "Objects/setobject.c", pyFns := ["set_lookkey", "set_do_lookup", "set_compare_entry_lock_held", "set_add_entry_takeref"]
    statement := "For every key protocol: an __eq__ that raises ends the probe with that exception, in the state it left; and when CPython's re-check fires, that is when the table pointer differs, or the entry, inside the table as it stands now, no longer holds startkey, the lookup restarts on any answer and the add restarts on an answer of no."
    source := "setobject.c:153-160, :286-295", status := .proven
    prop := ``SetProbeFailure, thm := some ``setProbeFailure_proven
    notes := "Narrowed twice: past the end of a new, smaller table at the old address the entry reads the freed table's stale bytes (SetObj.mem), which may still hold startkey; set-probe-failure-unguarded (no guard), set-lookup-restarts-on-resize and set-add-restarts-on-resize are refuted in the bug's own configuration." },
  { id := "set-probe-failure-unguarded", pyFile := "Objects/setobject.c", pyFns := ["set_compare_entry_lock_held"]
    statement := "When the table pointer differs or the entry no longer reads as startkey in the table, the lookup restarts on any answer."
    source := "the round-2 form of set-probe-failure", status := .refuted
    prop := ``SetProbeFailureUnguarded, thm := some ``setProbeFailureUnguarded_refuted
    bug := some "dictset-set-lookup-table-aba"
    notes := "aba_probe, the reproducer's sizes: 1024-slot table, e at entry 700, refilled to 128 slots at the same address; entry 700 is past the end, the table reads NULL there, but the pointer reads the stale e, so CPython does not restart." },
  { id := "set-lookup-restarts-on-resize", pyFile := "Objects/setobject.c", pyFns := ["set_compare_entry_lock_held"]
    statement := "When __eq__ has replaced the table by one of another size, the lookup starts over."
    source := "the broad form of set-probe-failure", status := .refuted
    prop := ``SetLookupRestartsOnResize, thm := some ``setLookupRestartsOnResize_refuted
    bug := some "dictset-set-lookup-table-aba"
    notes := "aba_probe, the reproducer's sizes: __eq__ clears the set and refills it to 128 slots, and the allocator hands back the freed 1024-slot block with its bytes; the re-check at :159 reads the stale e at entry 700 and passes. The discard then writes a dummy past the end and drops used to 39 for 40 keys, none of them e: the reference the reproducer's Py_DECREF frees." },
  { id := "set-add-restarts-on-resize", pyFile := "Objects/setobject.c", pyFns := ["set_add_entry_takeref"]
    statement := "When __eq__ has replaced the table by one of another size and answers no, the add starts over."
    source := "the broad form of set-probe-failure", status := .refuted
    prop := ``SetAddRestartsOnResize, thm := some ``setAddRestartsOnResize_refuted
    bug := some "dictset-set-lookup-table-aba"
    notes := "aba_probe: the add goes on from entry 700 to entry 701 of the old block, past the end of the 128-slot table, and stores there; used becomes 41 for 40 keys, CPython's len(s) one over." },
  { id := "set-contains-body", pyFile := "Objects/setobject.c",
    pyFns := ["_PySet_Contains", "set_contains", "set___contains___impl", "frozenset___contains___impl",
      "set_compare_frozenset", "set_do_lookup", "set_contains_entry"]
    statement := "On a well-formed table, for every honest key protocol and every relation saying which keys are sets: _PySet_Contains, set_contains (1 or 0), set.__contains__ and frozenset.__contains__ answer what the list answers, whichever compare function the search takes, and change nothing."
    source := "setobject.c:2544-2593, :2606-2626, :171-193, :220-248", status := .proven
    prop := ``SetContainsBody, thm := some ``setContainsBody_proven },
  { id := "set-frozen-identity-first", pyFile := "Objects/setobject.c",
    pyFns := ["set_compare_frozenset", "set_compare_entry_lock_held"]
    statement := "On a key whose hash changed after it went in, an exact frozenset finds the object at its slot by identity and a set walks past it."
    source := "setobject.c:144, :180-182", status := .proven
    prop := ``FrozenIdentityFirst, thm := some ``frozenIdentityFirst_proven
    notes := "A difference between the twins, new in 3.15. It needs a key that breaks the hash contract, and nothing is wrong with either answer. Run against CPython by hand; the difftest's objects keep their hash." },
  { id := "set-contains-retry", pyFile := "Objects/setobject.c",
    pyFns := ["_PySet_Contains", "set_contains", "set___contains___impl", "frozenset___contains___impl",
      "set_unhashable_type"]
    statement := "For every key protocol and every relation saying which keys are sets, in _PySet_Contains, set_contains, set.__contains__ and frozenset.__contains__: __hash__ runs first and its effect stands; a failure from a set key that is a TypeError or a subclass (PyErr_ExceptionMatches) is retried with frozenset_hash_impl of the key as it stands after __hash__, by set_lookkey for a set and one set_compare_frozenset walk for a frozenset; any other failure is set_unhashable_type's exception, in the state __hash__ left; a good hash goes on from that state; set_contains gives 1, 0 or the exception and set.__contains__ the bool or the exception, on every path."
    source := "setobject.c:2544-2626", status := .proven
    prop := ``SetContainsRetry, thm := some ``setContainsRetry_proven
    notes := "The exact-type test of set_unhashable_type is set-unhashable-type; the retry test is the subclass relation Proto.isTypeError. teSub_probe: a set subclass whose __hash__ raises a TypeError subclass is retried, as on 3.15.2." },
  { id := "set-unhashable-type", pyFile := "Objects/setobject.c", pyFns := ["set_unhashable_type"]
    statement := "For every key protocol: an exception whose type is exactly TypeError becomes TypeError(\"cannot use '%T' as a set element (%S)\") with the key's type name and the old message; any other exception, a TypeError subclass among them, is re-raised unchanged."
    source := "setobject.c:345-359", status := .proven
    prop := ``SetUnhashableType, thm := some ``setUnhashableType_proven },
  { id := "set-lookkey-body", pyFile := "Objects/setobject.c", pyFns := ["set_lookkey"]
    statement := "For every key protocol: an exact frozenset runs one set_compare_frozenset walk of so->table and so->mask, which never asks for a restart, and its slot or exception is the answer; anything else runs set_compare_entry_lock_held in the do-while, where a walk that asks for a restart starts again from the state __eq__ left, with that state's table and mask, and a slot or exception ends it. On the same table the two give different slots."
    source := "setobject.c:413-433", status := .proven
    prop := ``SetLookkeyBody, thm := some ``setLookkeyBody_proven
    notes := "The restart test is CPython's pointer test, with an allocator that can reuse a freed address (set-lookup-restarts-on-resize, refuted, bugs/dictset-set-lookup-table-aba.yaml); every read of an entry, in the walks, the re-check and the entry functions, goes through the pointer and past the end of a table reads the freed block's stale bytes (SetObj.mem). lookkey_dispatch_probe shows the dispatch is observable." },
  { id := "set-add-step-branches", pyFile := "Objects/setobject.c", pyFns := ["set_add_entry_takeref"]
    statement := "For every key protocol, one step of the add's walk: on the branches that call no __eq__, in the state as it is, a NULL entry ends the walk there with the freeslot it had; the very object is found_active whatever __eq__ would answer; two exact str that unicode_eq calls equal are found_active; another hash is passed with mask and freeslot as they were; a dummy becomes the freeslot, replacing any earlier one. An answer of no from __eq__ with the table and entry unchanged goes on with the mask read again from the state __eq__ left and the same freeslot."
    source := "setobject.c:275-302", status := .proven
    prop := ``AddStepBranches, thm := some ``addStepBranches_proven
    notes := "nan_identity_probe: s = {x}; s.add(x) keeps one element for a key not equal to itself; last_dummy_probe: with dummies at 0 and 6 on the path the add stores at 6 and iteration gives [2, 4]. Both as on 3.15.2 (probed)." },
  { id := "set-look-step-branches", pyFile := "Objects/setobject.c", pyFns := ["set_compare_entry_lock_held", "set_compare_frozenset"]
    statement := "For every key protocol and both compare functions, in the state as it is: a NULL entry ends the block there; the very object is found with no call to __eq__; a dummy is passed; an entry with another hash and another object is passed."
    source := "setobject.c:138-165, :172-193", status := .proven
    prop := ``LookStepBranches, thm := some ``lookStepBranches_proven
    notes := "nan_identity_probe: x in {x} is True for a key not equal to itself, as on 3.15.2." },
  { id := "set-add-restart", pyFile := "Objects/setobject.c", pyFns := ["set_add_entry_takeref"]
    statement := "For every key protocol, step by step and turn by turn: a step that ends the block ends the walk with it, one that goes on moves to the next entry with the mask and freeslot it left, a finished block moves to the next probe with that mask; a turn that ends in an exception, found_active, a restart, a NULL with no freeslot (store, fill and used grow, resize at the load limit), a NULL with a freeslot still a dummy (store there, used grows), or a NULL with a freeslot that __eq__ refilled (restart) does exactly that, each from the state __eq__ left."
    source := "setobject.c:252-335", status := .proven
    prop := ``SetAddRestart, thm := some ``setAddRestart_proven
    notes := "freeslot_refill_probe and restart_probe reach the refill re-check and the restart with a mutating __eq__ and give CPython's table order ([4, 2, 3] and [2]). The table test is CPython's pointer test, with an allocator that can reuse a freed address (set-add-restarts-on-resize, refuted); the freeslot test and stores read and write through the pointer, so a freeslot past the end of a new table is the freed table's dummy (aba_freeslot_probe: no restart, the key stored there, used one over)." },
  { id := "set-update-iterable-body", pyFile := "Objects/setobject.c", pyFns := ["set_update_iterable_lock_held"]
    statement := "For every key protocol and iterator, turn by turn: a failed PyObject_GetIter is the result; each PyIter_Next runs in the state the last turn left and may raise (the result), end the loop, or yield a key that set_add_key adds; a failed add is the result in the state it left, and otherwise the loop goes on from there."
    source := "setobject.c:1221-1244", status := .proven
    prop := ``SetUpdateIterableBody, thm := some ``setUpdateIterableBody_proven },
  { id := "set-update-iterable-refines", pyFile := "Objects/setobject.c", pyFns := ["set_update_iterable_lock_held"]
    statement := "set.update(iterable) for an honest key protocol from any well-formed set: a failed __iter__ changes nothing; otherwise an add runs out of memory for a set PyMem_NEW cannot hold, or every item is added in order, the set stays well formed and holds the keys of the list model, and the iterator's exception, if any, is the result."
    source := "set.update docstring; setobject.c:1221-1244", status := .proven
    prop := ``SetUpdateIterableRefines, thm := some ``setUpdateIterableRefines_proven },
  { id := "set-intersection-branches", pyFile := "Objects/setobject.c", pyFns := ["set_intersection"]
    statement := "For every key protocol, argument and iterator: so == other is set_copy_impl(so); any other set, a subclass with its own __iter__ too, takes the two-set branch; anything else runs the generic loop on a new result in focus with so among the peers and hands back the result or the exception; a failed PyObject_GetIter is the result."
    source := "setobject.c:1708-1791", status := .proven
    prop := ``SetIntersectionBranches, thm := some ``setIntersectionBranches_proven
    notes := "With set-inter-refines (two sets), set-inter-iter-refines (the generic branch, honest) and set-inter-iter-body (each turn of the generic loop, any protocol)." },
  { id := "set-inter-iter-refines", pyFile := "Objects/setobject.c", pyFns := ["set_intersection"]
    statement := "set_intersection with an iterable that is not a set, for an honest key protocol, from a well-formed set: either an add runs out of memory for a result PyMem_NEW cannot hold, or the result is a new well-formed set holding exactly the items the set holds, although the loop stops once the result has caught up with the set, and the set is unchanged."
    source := "set.intersection docstring; setobject.c:1756-1790", status := .proven
    prop := ``SetInterIterRefines, thm := some ``setInterIterRefines_proven
    notes := "The early stop at :1772-1775 loses nothing: a result whose keys the set all holds and that is as large as the set holds all of it (caught_up, by pigeonhole). The iterable here has no failing __iter__ and no exception at the end; set-intersection-branches has those." },
  { id := "set-isdisjoint-branches", pyFile := "Objects/setobject.c", pyFns := ["set_isdisjoint_impl"]
    statement := "For every key protocol and iterator: so == other answers whether so is empty and changes nothing; only an exact set or frozenset takes the two-set branch, so an instance of a set subclass goes through its type's __iter__ and the generic loop, as any other iterable does."
    source := "setobject.c:1910-1968", status := .proven
    prop := ``SetIsdisjointBranches, thm := some ``setIsdisjointBranches_proven
    notes := "isdisjoint_sub_probe: {1}.isdisjoint(S([2])) is False for S whose __iter__ yields 1, as on 3.15.2; walking S's table would answer True." },
  { id := "set-disjoint-iter-refines", pyFile := "Objects/setobject.c", pyFns := ["set_isdisjoint_impl"]
    statement := "The generic branch of set_isdisjoint for an honest key protocol on a well-formed set: a failed __iter__ is the result; an item the set holds answers False at once, before any later failure; otherwise the iterator's exception, if any, else True; nothing changes."
    source := "set.isdisjoint docstring; setobject.c:1948-1967", status := .proven
    prop := ``SetDisjointIterRefines, thm := some ``setDisjointIterRefines_proven },
  { id := "set-shuffle-bits-bijective", pyFile := "Objects/setobject.c", pyFns := ["_shuffle_bits"]
    statement := "For every 64-bit word, _shuffle_bits gives a 64-bit word and the explicit unshuffleBits undoes it, and it undoes unshuffleBits: a bijection, so distinct hash fields stay distinct before the xor; and it is the only function on 64-bit words that unshuffleBits undoes."
    source := "setobject.c:953-957; invariant", status := .proven
    prop := ``ShuffleBitsBijective, thm := some ``shuffleBitsBijective_proven
    notes := "The last conjunct makes any other shuffle fail, a bijective one too; proved on BitVec 64 and carried to Py_uhash_t values." },
  { id := "set-shuffle-bits-values", pyFile := "Objects/setobject.c", pyFns := ["_shuffle_bits", "frozenset_hash_impl"]
    statement := "_shuffle_bits is ((h ^ 89869747) ^ (h << 16)) * 3644798167 on 64 bits at 0, 1, 2**64 - 1, 2**63 and 12345, and through frozenset_hash_impl the hashes of frozenset(), frozenset({0}), frozenset({1, 2}) and frozenset(range(10)) are those CPython 3.15.2 gives."
    source := "setobject.c:953-957, :972-1012; hash() on 3.15.2", status := .proven
    prop := ``ShuffleBitsValues, thm := some ``shuffleBitsValues_proven
    notes := "Values, not a general law: set-frozenset-hash-active holds for any shuffle; this entry pins the shuffle itself." },
  { id := "set-dealloc-order", pyFile := "Objects/setobject.c", pyFns := ["set_dealloc"]
    statement := "For every world and hooks: set_dealloc runs PyObject_ClearWeakRefs exactly when the set has a weak reference list, before it releases the keys, which happens in the world the callbacks left."
    source := "setobject.c:733-754; Include/internal/pycore_weakref.h:46-52", status := .proven
    prop := ``SetDeallocOrder, thm := some ``setDeallocOrder_proven
    notes := "Scope: the key decrefs and frees are the dropKeys hook (finalization scope limit, as in gen-dealloc-finalizers); PyObject_ClearWeakRefs is the clearWeakrefs hook." },
  { id := "set-merge-refines", pyFile := "Objects/setobject.c",
    pyFns := ["set_merge_lock_held"]
    statement := "set_merge_lock_held from another well-formed set, for an honest protocol: on all three paths, the copy of an equal-sized table, the clean reinsertion into an empty one, and the loop, the result holds what the receiver held and the source's keys it did not; the one way to fail is a table PyMem_NEW refuses. From itself it does nothing."
    source := "setobject.c:828-898", status := .proven
    prop := ``SetMergeRefines, thm := some ``setMergeRefines_proven },
  { id := "set-copy-refines", pyFile := "Objects/setobject.c",
    pyFns := ["set_copy_impl", "set_copy_untracked_lock_held"]
    statement := "A copy of a well-formed set is a new well-formed set with the same entries, and the original is unchanged; the one way to fail is a table PyMem_NEW refuses."
    source := "setobject.c:1570-1602", status := .proven
    prop := ``SetCopyRefines, thm := some ``setCopyRefines_proven },
  { id := "set-for-iter-body", pyFile := "Objects/setobject.c",
    pyFns := []
    statement := "The PyIter_Next loop of the set methods, turn by turn, for any iterator: exhaustion stops it, an exception from the step or the body is the result in the state it left, the body can stop it, and the next step runs on the state this turn left."
    source := "setobject.c:1232-1243, :1762-1778, :1952-1967", status := .proven
    prop := ``ForIterBody, thm := some ``forIterBody_proven },
  { id := "set-inter-iter-body", pyFile := "Objects/setobject.c", pyFns := ["set_intersection"]
    statement := "One turn of the generic loop of set_intersection, for every key protocol: PyObject_Hash runs __hash__, whose failure is the result in the state it left; a failed lookup is the result; a key so does not hold does nothing; and a key it holds goes in and stops the loop when the result has caught up with so as so is now."
    source := "setobject.c:1763-1776", status := .proven
    prop := ``InterIterBody, thm := some ``interIterBody_proven },
  { id := "set-iter-routes", pyFile := "Objects/setobject.c",
    pyFns := ["set_update_iterable_lock_held", "set_isdisjoint_impl"]
    statement := "The routes of the set methods on what is not a set, for every key protocol and iterator: a failed PyObject_GetIter is the result, and otherwise each runs its loop on the state __iter__ left."
    source := "setobject.c:1226-1229, :1948-1950, :2009-2011, :2456-2459", status := .proven
    prop := ``SetIterRoutes, thm := some ``setIterRoutes_proven },
  { id := "set-inter-refines", pyFile := "Objects/setobject.c", pyFns := ["set_intersection"]
    statement := "set_intersection of two sets, for an honest protocol: the entries of the one walked, which is the smaller, that the other holds, so the result's objects come from the smaller; the original sets are unchanged."
    source := "setobject.c:1723-1755", status := .proven
    prop := ``SetInterRefines, thm := some ``setInterRefines_proven
    notes := "The set branch; set-intersection-branches and set-inter-iter-body have the others." },
  { id := "set-diff-update-refines", pyFile := "Objects/setobject.c", pyFns := []
    statement := "set_difference_update_internal from another set, for an honest protocol: what equals a key of the other goes, on the loop and on the route through set_intersection; the one way to fail is a table too big."
    source := "setobject.c:1970-2029", status := .proven
    prop := ``SetDiffUpdateRefines, thm := some ``setDiffUpdateRefines_proven
    notes := "The set branch only; the row stays todo until the iterable branch has a theorem." },
  { id := "set-sym-update-refines", pyFile := "Objects/setobject.c",
    pyFns := ["set_symmetric_difference_update_set"]
    statement := "set_symmetric_difference_update from another set, for an honest protocol: what the two share goes and what only the other has comes in; the one way to fail is a table too big. From itself it clears."
    source := "setobject.c:2257-2282, :2295-2334", status := .proven
    prop := ``SetSymUpdateRefines, thm := some ``setSymUpdateRefines_proven },
  { id := "set-subset-refines", pyFile := "Objects/setobject.c", pyFns := []
    statement := "set_issubset from another set, for an honest protocol: the list answer, on the size shortcut as well as through the loop, and neither set changes."
    source := "setobject.c:2420-2435", status := .proven
    prop := ``SetSubsetRefines, thm := some ``setSubsetRefines_proven
    notes := "The set branch only; the row stays todo until the other branch has a theorem." },
  { id := "set-disjoint-refines", pyFile := "Objects/setobject.c", pyFns := ["set_isdisjoint_impl"]
    statement := "set_isdisjoint with an exact set, for an honest protocol: the list answer, whichever of the two it walks, and neither set changes."
    source := "setobject.c:1924-1946", status := .proven
    prop := ``SetDisjointRefines, thm := some ``setDisjointRefines_proven
    notes := "The exact-set branch; set-isdisjoint-branches and set-disjoint-iter-refines have the others." },
  { id := "set-add-trusts-yes", pyFile := "Objects/setobject.c", pyFns := ["set_add_entry_takeref"]
    statement := "set_add_entry and set_lookkey differ on an __eq__ that answers yes and changes the table: the lookup restarts, the add stops and treats the key as present."
    source := "setobject.c:159-162 against :290-295", status := .proven
    prop := ``SetAddTrustsYes, thm := some ``setAddTrustsYes_proven
    notes := "Pins the order at :290-295: the yes is trusted before the table is re-checked. trusts_yes_probe: S = {a}, a.__eq__ clears S and answers yes; S.add(b) leaves S empty, where a body re-checking first gives {b} (3.15.2 leaves S empty). It needs an __eq__ that lies about its own effect, and nothing goes wrong in memory." },
  { id := "set-hash-failure", pyFile := "Objects/setobject.c", pyFns := ["set_add_key", "set_contains_key", "set_discard_key"]
    statement := "For every key protocol: __hash__ runs first, as Python code; when it raises, each of set_add_key, set_contains_key and set_discard_key raises set_unhashable_type's exception in the state __hash__ left, and when it answers, each goes on to its entry function with that hash from that state."
    source := "setobject.c:600-631", status := .proven
    prop := ``SetHashFailure, thm := some ``setHashFailure_proven },
  { id := "set-hash-failure-unchanged", pyFile := "Objects/setobject.c", pyFns := ["set_add_key", "set_contains_key", "set_discard_key"]
    statement := "A hash that raises leaves the set unchanged."
    source := "the statement withdrawn from set-hash-failure", status := .refuted
    prop := ``SetHashFailureUnchanged, thm := some ``setHashFailureUnchanged_refuted
    bug := some "dictset-set-hash-failure-mutates"
    notes := "False: a __hash__ that does s.add(99) and raises TypeError leaves 99 in s after s.add, s.discard, s.remove and in (hashAdds_probe). Not a defect." },
  { id := "odict-twins-agree", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_get_index", "_odict_resize", "_odict_add_new_node", "_odict_remove_node"]
    statement := "For keys keeping the contract, the C and pure-Python OrderedDict hold the same keys in the same order after any program of __setitem__, __delitem__ and move_to_end."
    source := "odictobject.c:3-4: necessarily explicitly equivalent to the pure Python class", status := .open
    prop := ``OdictTwinsAgree
    notes := "Not proved. Needs an invariant tying od_fast_nodes to dk_entries across the deferred _odict_resize, and one for the link heap." },
  { id := "dict-view-len", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "The length of any view of a well-formed dict is the length of the association list."
    source := "Doc/library/stdtypes.rst: dictionary view objects", status := .proven
    prop := ``ViewLen, thm := some ``viewLen_proven },
  { id := "dict-view-iter-order", pyFile := "Objects/dictobject.c",
    pyFns := ["dictkeys_iter", "dictitems_iter", "dictvalues_iter", "dictkeys_reversed",
      "dictitems_reversed", "dictvalues_reversed"]
    statement := "Iterating a view of a well-formed dict of either table form yields the association list in order, or reversed, and each view gives the iterator of its kind."
    source := "Doc/library/stdtypes.rst: views iterate in insertion order", status := .proven
    prop := ``ViewIterOrder, thm := some ``viewIterOrder_proven },
  { id := "dict-keys-view-contains", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "x in d.keys() is x in d."
    source := "Doc/library/stdtypes.rst", status := .proven
    prop := ``KeysViewContains, thm := some ``keysViewContains_proven },
  { id := "odict-list-ends", pyFile := "Objects/odictobject.c", pyFns := []
    statement := "Adding a node at either end changes the list as named and increments od_state."
    source := "odictobject.c:499: incremented whenever the LL changes", status := .proven
    prop := ``OdictListEnds, thm := some ``odictListEnds_proven },
  { id := "odict-remove-node", pyFile := "Objects/odictobject.c", pyFns := []
    statement := "Removing a node drops exactly that node and increments od_state."
    source := "odictobject.c:499", status := .proven
    prop := ``OdictRemoveNode, thm := some ``odictRemoveNode_proven },
  { id := "odict-clear-nodes", pyFile := "Objects/odictobject.c", pyFns := []
    statement := "Clearing the nodes empties the list and od_fast_nodes, resets the sentinel and increments od_state."
    source := "odictobject.c:794-813", status := .proven
    prop := ``OdictClearNodes, thm := some ``odictClearNodes_proven },
  { id := "odict-iter-start", pyFile := "Objects/odictobject.c",
    pyFns := []
    statement := "An OrderedDict iterator starts at the first or last node as asked, recording the current size and state."
    source := "odictobject.c:1938-1968", status := .proven
    prop := ``OdictIterStart, thm := some ``odictIterStart_proven
    notes := "Says where iteration starts, not how it proceeds; see odict-iter-bounded." },
  { id := "odict-new-empty", pyFile := "Objects/odictobject.c", pyFns := []
    statement := "A new OrderedDict has no nodes and an empty dict."
    source := "invariant", status := .proven
    prop := ``OdictNewEmpty, thm := some ``odictNewEmpty_proven },
  { id := "dict-getitem-suppressed", pyFile := "Objects/dictobject.c",
    pyFns := []
    statement := "For every key protocol, including a hash or comparison that raises, and every dict, PyDict_GetItem returns without raising."
    source := "dictobject.c:2379-2388: PyDict_GetItem() suppresses all errors", status := .proven
    prop := ``GetItemSuppressed, thm := some ``getItemSuppressed_proven },
  { id := "dict-hash-failure", pyFile := "Objects/dictobject.c",
    pyFns := ["setitem_take2_lock_held", "PyDict_DelItem"]
    statement := "For every key protocol, including a __hash__ that changes the dict before it raises, when hashing the key raises, each of these, PyDict_DelItem with its frozendict test included, raises dict_unhashable_type's exception in the state __hash__ left, and does nothing else."
    source := "dictobject.c:2441-2460", status := .proven
    prop := ``HashFailureFamily, thm := some ``hashFailureFamily_proven },
  { id := "dict-pop-hash-order", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "With a key whose hash raises, PyDict_Pop answers not-found on an empty dict without hashing, and raises on a non-empty one, in the state __hash__ left."
    source := "dictobject.c:3295-3309", status := .proven
    prop := ``PopHashOrder, thm := some ``popHashOrder_proven },
  { id := "dict-compare-unicode-failure", pyFile := "Objects/dictobject.c", pyFns := ["compare_unicode_generic"]
    statement := "If __eq__ raises, compare_unicode_generic raises it, keeping whatever __eq__ did to the dict. If __eq__ replaced the table or the entry, it returns DKIX_KEY_CHANGED whatever __eq__ answered."
    source := "dictobject.c:1125-1151", status := .proven
    prop := ``CompareUnicodeFailure, thm := some ``compareUnicodeFailure_proven },
  { id := "dict-do-lookup-body", pyFile := "Objects/dictobject.c", pyFns := ["do_lookup"]
    statement := "One turn of the probe loop, at any position and for any check: a raising check ends the search with its exception; a negative answer is returned as it stands, which is how DKIX_KEY_CHANGED leaves; a positive one returns the index; zero goes on from the next slot, an empty slot ends the search, and a dummy goes on."
    source := "dictobject.c:1081-1123", status := .proven
    prop := ``DoLookupBody, thm := some ``doLookupBody_proven },
  { id := "dict-keysize-smallest", pyFile := "Objects/dictobject.c",
    pyFns := ["calculate_log2_keysize"]
    statement := "calculate_log2_keysize(m) is the smallest table of at least 8 slots with room for m."
    source := "dictobject.c:583", status := .proven
    prop := ``KeysizeSmallest, thm := some ``keysizeSmallest_proven },
  { id := "dict-estimate-smallest", pyFile := "Objects/dictobject.c",
    pyFns := ["estimate_log2_keysize"]
    statement := "estimate_log2_keysize(n) is calculate_log2_keysize((n*3+1)/2), and is the smallest table of at least 8 slots whose USABLE_FRACTION holds n."
    source := "dictobject.c:604-610", status := .proven
    prop := ``EstimateSmallest, thm := some ``estimateSmallest_proven },
  { id := "dict-getitem-body", pyFile := "Objects/dictobject.c", pyFns := ["dict_getitem"]
    statement := "PyDict_GetItem, for every key protocol: not a dict is silent; a failed hash goes to sys.unraisablehook; a failed lookup goes there too, unless its exception matches KeyError, the class or a subclass, which is dropped silently; and a good lookup, on the dict as __hash__ left it, gives its value."
    source := "dictobject.c:2379-2430", status := .proven
    prop := ``DictGetitemBody, thm := some ``dictGetitemBody_proven },
  { id := "dict-getitem-link", pyFile := "Objects/dictobject.c", pyFns := ["dict_getitem"]
    statement := "The model of PyDict_GetItem with its reports and the one the older theorems use agree on the value and the state."
    source := "model link", status := .proven
    prop := ``GetitemLink, thm := some ``getitemLink_proven },
  { id := "dict-del-known-hash-body", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_DelItem_KnownHash_LockHeld"]
    statement := "After its check, for every key protocol: a failed lookup is the result, in the state it left; no slot or no value is KeyError; and a value goes to delitem_common on that state."
    source := "dictobject.c:2958-2968", status := .proven
    prop := ``DelKnownHashBody, thm := some ``delKnownHashBody_proven },
  { id := "dict-subscript-body", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_Subscript", "_PyDict_SubscriptKnownHash"]
    statement := "d[key] after a good lookup, for every key protocol and any __missing__: a slot with a value gives it; otherwise an exact dict raises KeyError, while a subclass runs the special lookup, whose failure is the result, and calls what it finds on the state it left, either of which may have changed the dict."
    source := "dictobject.c:3755-3783", status := .proven
    prop := ``SubscriptBody, thm := some ``subscriptBody_proven },
  { id := "dict-checks", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_DelItem_KnownHash_LockHeld", "clear_lock_held", "pop_lock_held", "PyDict_SetItem", "PyDict_Contains",
      "dict_setdefault_ref_lock_held"]
    statement := "The opening tests of the writers: neither a dict nor a frozendict gets a SystemError, a frozendict gets the TypeError of frozendict_does_not_support, and a dict goes on to the body; clear_lock_held does nothing to either of the first two, and PyDict_Contains lets a frozendict through."
    source := "dictobject.c:2789-2806, :2941-2949, :3083-3085, :3280-3290, :4775-4786, :5249-5252", status := .proven
    prop := ``DictChecks, thm := some ``dictChecks_proven },
  { id := "dict-dict-merge-body", pyFile := "Objects/dictobject.c", pyFns := ["dict_dict_merge"]
    statement := "dict_dict_merge, for every key protocol and override: merging into itself or from an empty dict does nothing; an empty target takes a clone when the source is clean, and otherwise goes on with override forced to 1; anything else goes on as it is."
    source := "dictobject.c:4169-4205", status := .proven
    prop := ``DictDictMergeBody, thm := some ``dictDictMergeBody_proven },
  { id := "dict-merge-rest-body", pyFile := "Objects/dictobject.c", pyFns := ["dict_dict_merge"]
    statement := "The one big resize of dict_dict_merge runs only when the source does not fit, its failure ends the merge, and the loop starts from what it left, with the source in hand and its count as orig_size."
    source := "dictobject.c:4205-4217", status := .proven
    prop := ``MergeRestBody, thm := some ``mergeRestBody_proven },
  { id := "dict-merge-step-body", pyFile := "Objects/dictobject.c", pyFns := ["dict_dict_merge"]
    statement := "One step of the loop of dict_dict_merge, for each override: 1 stores; otherwise a failed test is the result, an absent key is stored from the state the test left, and a present key is skipped by 0 and raises KeyError under 2."
    source := "dictobject.c:4227-4243", status := .proven
    prop := ``MergeStepBody, thm := some ``mergeStepBody_proven },
  { id := "dict-resize-refines", pyFile := "Objects/dictobject.c",
    pyFns := ["dictresize", "build_indices_generic", "build_indices_unicode"]
    statement := "dictresize on a well-formed table of either form: a size of 64 bits or more raises MemoryError and changes nothing; otherwise the live entries move over in order to a well-formed combined table of that size, with the usable count left over, unicode exactly when the old one was and the caller allows it."
    source := "dictobject.c:2097-2129, :2155-2305", status := .proven
    prop := ``DictResizeRefines, thm := some ``dictResizeRefines_proven },
  { id := "dict-resize-invalidates-inline", pyFile := "Objects/dictobject.c",
    pyFns := ["invalidate_and_clear_inline_values"]
    statement := "When an instance's dict leaves the split form, its inline values are marked invalid and every value slot is emptied, the insertion-order array left as it was, and the dict is what now answers."
    source := "dictobject.c:2131-2139, :2229-2233", status := .proven
    prop := ``ResizeInvalidatesInline, thm := some ``resizeInvalidatesInline_proven },
  { id := "dict-dealloc", pyFile := "Objects/dictobject.c", pyFns := ["dict_dealloc"]
    statement := "A watcher that keeps a reference during dict_dealloc gets the dict as it left it, not cleared; without one the dict is gone."
    source := "dictobject.c:3605-3612", status := .proven
    prop := ``DictDeallocBody, thm := some ``dictDeallocBody_proven },
  { id := "dict-compare-generic-failure", pyFile := "Objects/dictobject.c", pyFns := ["compare_generic"]
    statement := "If __eq__ raises, compare_generic raises it, keeping whatever __eq__ did to the dict. If __eq__ replaced the table or the entry, it returns DKIX_KEY_CHANGED whatever __eq__ answered."
    source := "dictobject.c:1193-1204", status := .proven
    prop := ``CompareGenericFailure, thm := some ``compareGenericFailure_proven },
  { id := "dict-lookup-restarts", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "On DKIX_KEY_CHANGED, _Py_dict_lookup starts again on the current state of the dict."
    source := "dictobject.c:1379-1381", status := .proven
    prop := ``LookupRestarts, thm := some ``lookupRestarts_proven
    notes := "_Py_dict_lookup stays todo: its split branch is unproved." },
  { id := "dict-missing-hook", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "On a key absent from a well-formed dict, a subclass's __missing__ decides the result: its value, or its exception, and it may change the dict."
    source := "Doc/library/stdtypes.rst, d[key]", status := .proven
    prop := ``MissingHook, thm := some ``missingHook_proven },
  { id := "dict-setdefault-no-crash", pyFile := "Objects/dictobject.c",
    pyFns := ["dict_setdefault_ref_lock_held", "dict_setdefault_impl"]
    statement := "For every key type keeping the hash/eq contract, dict.setdefault on a fresh instance __dict__ never dereferences NULL."
    source := "invariant: no crash", status := .refuted
    prop := ``SetdefaultNoCrash, thm := some ``setdefaultNoCrash_refuted
    bug := some "dictset-setdefault-split-null"
    notes := "A str-subclass key equal to a shared key this dict has no value for. SIGSEGV from pure Python." },
  { id := "odict-no-stale-node", pyFile := "Objects/odictobject.c",
    pyFns := []
    statement := "After any program of od[k] = v and dict.popitem(od), od.popitem() does not dereference NULL and iteration yields no more items than the list has nodes."
    source := "invariant: no crash, no hang", status := .refuted
    prop := ``OdictNoStaleNode, thm := some ``odictNoStaleNode_refuted
    bug := some "dictset-odict-stale-fast-nodes" },
  { id := "odict-iter-bounded", pyFile := "Objects/odictobject.c",
    pyFns := []
    statement := "After any such program, iteration over an OrderedDict yields no more items than the list has nodes."
    source := "invariant: no hang", status := .refuted
    prop := ``OdictIterBounded, thm := some ``odictIterBounded_refuted
    bug := some "dictset-odict-stale-fast-nodes" },
  { id := "odict-index-raw-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_get_index_raw"]
    statement := "For every dict, key and hash: the index that the lookup finds; for DKIX_EMPTY the dk_nentries of the keys object from before the lookup; -1 with the exception of the lookup."
    source := "odictobject.c:536-555", status := .proven
    prop := ``OdObj.IndexRawBody, thm := some ``OdObj.indexRawBody_proven
    notes := "Any type of key, any dict and any state; __hash__, __eq__ and finalizers can raise and change anything. Fixes one function (OdObj.indexRaw_unique); wrong functions in DictSet/OdObjWrong.lean. Whether that keys object still exists after a lookup that changed the dict is no claim." },
  { id := "odict-find-node-hash-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_find_node_hash"]
    statement := "For every od, key and hash: NULL without a lookup for an empty list, NULL with the exception of the resize or the lookup, else od_fast_nodes at the index."
    source := "odictobject.c:619-631", status := .proven
    prop := ``OdObj.FindHashBody, thm := some ``OdObj.findHashBody_proven
    notes := "Any type of key, any dict and any state; __hash__, __eq__ and finalizers can raise and change anything. Fixes one function (OdObj.findHash_unique); wrong functions in DictSet/OdObjWrong.lean." },
  { id := "odict-find-node-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_find_node"]
    statement := "For every od and key: NULL without a call of hash for an empty list; else hash(key), once, whose exception goes out before any lookup, and then as _odict_find_node_hash."
    source := "odictobject.c:634-650", status := .proven
    prop := ``OdObj.FindBody, thm := some ``OdObj.findBody_proven
    notes := "Any type of key, any dict and any state; __hash__, __eq__ and finalizers can raise and change anything. Fixes one function (OdObj.find_unique); wrong functions in DictSet/OdObjWrong.lean." },
  { id := "odict-lookup-in-step", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_get_index_raw", "_odict_find_node_hash", "_odict_find_node"]
    statement := "In an od that is in step, a key equal to that of an entry gives the index of the entry and the node of its key; any other key gives the number of entries and NULL; nothing changes."
    source := "odictobject.c:42-53, 606: od_fast_nodes and dk_entries are in sync", status := .proven
    prop := ``OdObj.LookupLaw, thm := some ``OdObj.lookupLaw_proven
    notes := "Keys with a well-behaved == and hash, as documented for dict keys, and an od that is in step, the type invariant (InStep; a method of dict called on the od, as dict.popitem(od), can end it), for any probe order of the index table. Exceptions are in the -any entry." },
  { id := "odict-popkey-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_popkey_hash"]
    statement := "For every od, key, hash and failobj: the lookup of the node, then the node is cleared, then the dict pops the key, each exception going out with what is done by then; the value popped, failobj for an entry or a node that is not there, KeyError(key) without a node and a failobj."
    source := "odictobject.c:1080-1113", status := .proven
    prop := ``OdObj.PopkeyBody, thm := some ``OdObj.popkeyBody_proven
    notes := "Any type of key, any dict and any state; __hash__, __eq__ and finalizers can raise and change anything. Fixes one function (OdObj.popkey_unique); wrong functions in DictSet/OdObjWrong.lean. For a node without an entry and a NULL failobj the result is Py_NewRef(NULL), of which nothing is said (bug dictset-odict-stale-fast-nodes)." },
  { id := "odict-popkey-in-step", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_popkey_hash"]
    statement := "In an od that is in step, pop(k) gives the value of the pair with a key equal to k and removes exactly that pair from the list and the dict; without such a pair it gives failobj or raises KeyError(k), and nothing changes."
    source := "doc: OrderedDict, dict.pop", status := .proven
    prop := ``OdObj.PopkeyLaw, thm := some ``OdObj.popkeyLaw_proven
    notes := "Keys with a well-behaved == and hash, as documented for dict keys, and an od that is in step, the type invariant (InStep; a method of dict called on the od, as dict.popitem(od), can end it), for any probe order of the index table. Exceptions are in the -any entry." },
  { id := "odict-popitem-any", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_popitem_impl"]
    statement := "For every od: KeyError('dictionary is empty') for an empty list, else the key of the last node, or of the first one for last=False, with what _odict_popkey_hash gives for it and its stored hash; its exceptions go out."
    source := "odictobject.c:1157-1178", status := .proven
    prop := ``OdObj.PopitemBody, thm := some ``OdObj.popitemBody_proven
    notes := "Any type of key, any dict and any state; __hash__, __eq__ and finalizers can raise and change anything. Fixes one function (OdObj.popitem_unique); wrong functions in DictSet/OdObjWrong.lean. A list with a first node has a last one, a type invariant. For a node without an entry the result of _odict_popkey_hash is Py_NewRef(NULL), of which nothing is said, as in odict-popkey-any. The MemoryError of the new pair is not in the model." },
  { id := "odict-popitem-in-step", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_popitem_impl"]
    statement := "In an od that is in step, popitem(last) gives the last pair, or the first one for last=False, and removes exactly this pair from the list and the dict; KeyError if there is none."
    source := "doc: OrderedDict.popitem: LIFO order if last is true or FIFO order if false", status := .proven
    prop := ``OdObj.PopitemLaw, thm := some ``OdObj.popitemLaw_proven
    notes := "Keys with a well-behaved == and hash, as documented for dict keys, and an od that is in step, the type invariant (InStep; a method of dict called on the od, as dict.popitem(od), can end it), for any probe order of the index table. Exceptions are in the -any entry." },
  { id := "odict-nextkey-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odictiter_nextkey_lock_held", "odictiter_nextkey"]
    statement := "For every od and iterator, the step to the next key: the end, the two RuntimeErrors with what each leaves in the iterator, an exception of the lookup or KeyError(key) which clear di_current, and else the current key, the next one being that of the node after it, or before it for a reversed iterator."
    source := "odictobject.c:1740-1805", status := .proven
    prop := ``OdObj.NextkeyBody, thm := some ``OdObj.nextkeyBody_proven
    notes := "Any type of key, any dict and any state; __hash__, __eq__ and finalizers can raise and change anything. Fixes one function (OdObj.nextkey_unique); wrong functions in DictSet/OdObjWrong.lean." },
  { id := "odict-iternext-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odictiter_iternext_lock_held"]
    statement := "For every od and iterator, next(it): the step of the key; the key, the value or the pair (key, value) by the kind; an exception of the lookup of the value, or KeyError(key), drops the od and the current key."
    source := "odictobject.c:1808-1863", status := .proven
    prop := ``OdObj.IternextBody, thm := some ``OdObj.iternextBody_proven
    notes := "Any type of key, any dict and any state; __hash__, __eq__ and finalizers can raise and change anything. Fixes one function (OdObj.iternext_unique); wrong functions in DictSet/OdObjWrong.lean. The reuse of di_result is an operation of the world (resultFree, recycle), so which tuple object items() gives is not fixed. Of the MemoryErrors only that of the new tuple is in the model. di_odict is read again after the step (:1822); the model takes it to be the same od." },
  { id := "odict-iter-in-step", pyFile := "Objects/odictobject.c",
    pyFns := ["odictiter_nextkey_lock_held", "odictiter_iternext_lock_held"]
    statement := "In an od that is in step and that nothing changes, a new iterator over keys(), values() or items(), or its reversed(), gives every pair once, in the order of the od or backwards, and then ends."
    source := "doc: OrderedDict: remembers insertion order; views support reversed()", status := .proven
    prop := ``OdObj.IterLaw, thm := some ``OdObj.iterLaw_proven
    notes := "Keys with a well-behaved == and hash, as documented for dict keys, and an od that is in step, the type invariant (InStep; a method of dict called on the od, as dict.popitem(od), can end it), for any probe order of the index table. Exceptions are in the -any entry." },
  { id := "odict-dealloc-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_dealloc"]
    statement := "For every od: its __dict__ is let go, then the callbacks of its weak references run in the order of their list, each with the reference dead and its exception stopping nothing, then the keys of the nodes are let go, first to last, and the dict last."
    source := "odictobject.c:1424-1434", status := .proven
    prop := ``OdObj.DeallocBody, thm := some ``OdObj.deallocBody_proven
    notes := "Any finalizers and callbacks. The two loops and the calls are as in meth_dealloc (TypeObj/MethObj.lean). Wrong functions in DictSet/OdObjWrong.lean." },
  { id := "odict-resize-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_resize"]
    statement := "For every od: a new table of the size of the index table of the dict, whose MemoryError goes out; every node, from od_first on, is put at the index that the lookup of its key and stored hash gives; an exception of a lookup goes out and the od keeps its old table; at the end the od has the new table, its size, and the keys object that the dict has then."
    source := "odictobject.c:561-594", status := .proven
    prop := ``OdObj.ResizeBody, thm := some ``OdObj.resizeBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean). Takes that the fields of an od are read as they were written (Mem), a type invariant. The statement holds for one outcome only (OdObj.resize_unique); wrong functions in DictSet/OdTableWrong.lean." },
  { id := "odict-get-index-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_get_index"]
    statement := "For every od, key and hash: if the table is for another keys object or has another size, _odict_resize first, whose exceptions go out; else no resize; then what _odict_get_index_raw gives."
    source := "odictobject.c:598-615", status := .proven
    prop := ``OdObj.GetIndexBody, thm := some ``OdObj.getIndexBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. The statement holds for one outcome only (OdObj.getIndex_unique); wrong functions in DictSet/OdTableWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-add-head-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_add_head"]
    statement := "For every od with a list l and a node that is not in it: the list is the node and then l, linked both ways, od_state counts one more modulo 2^64, and no other field of the od or of another node is different."
    source := "odictobject.c:653-664", status := .proven
    prop := ``OdObj.AddHeadBody, thm := some ``OdObj.addHeadBody_proven
    notes := "That the list is linked both ways and has no node twice (Lists) is a type invariant; that the node is not in it is what both callers see to. Wrong functions in DictSet/OdTableWrong.lean." },
  { id := "odict-add-tail-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_add_tail"]
    statement := "For every od with a list l and a node that is not in it: the list is l and then the node, linked both ways, od_state counts one more modulo 2^64, and no other field of the od or of another node is different."
    source := "odictobject.c:667-678", status := .proven
    prop := ``OdObj.AddTailBody, thm := some ``OdObj.addTailBody_proven
    notes := "As odict-add-head-any. Wrong functions in DictSet/OdTableWrong.lean." },
  { id := "odict-add-new-node-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_add_new_node"]
    statement := "For every od, key and hash: the index of the key, whose exception goes out with nothing added; if the table has a node there nothing changes; else a new node, whose MemoryError goes out, with this key and hash, at the end of the list and in the table at that index."
    source := "odictobject.c:682-716", status := .proven
    prop := ``OdObj.AddNewBody, thm := some ``OdObj.addNewBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Takes that the fields of an od are read as they were written (Mem), a type invariant. The KeyError of :691-692 needs a negative index without an exception, which no callee gives. The statement holds for one outcome only (OdObj.addNew_unique); wrong functions in DictSet/OdTableWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-remove-node-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_remove_node"]
    statement := "For every od and node: a node of the list, at any place, is taken out and has two NULL pointers, the others keep their order and are linked both ways; for a node that is out already only od_state changes. od_state counts one more in both cases."
    source := "odictobject.c:727-743", status := .proven
    prop := ``OdObj.RemoveNodeBody, thm := some ``OdObj.removeNodeBody_proven
    notes := "That the list is linked both ways and has no node twice (Lists) is a type invariant. Wrong functions in DictSet/OdTableWrong.lean." },
  { id := "odict-clear-node-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_clear_node"]
    statement := "For every od, node or NULL, key and hash: nothing, without a lookup, for an empty list; else the index of the key, whose exception goes out with the list as it is; the node is the one passed, or for NULL that of the table; without one nothing changes; else its place in the table is emptied, then it leaves the list, then its key is let go."
    source := "odictobject.c:762-792", status := .proven
    prop := ``OdObj.ClearNodeBody, thm := some ``OdObj.clearNodeBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Takes that the fields of an od are read as they were written (Mem), a type invariant. The statement holds for one outcome only (OdObj.clearNode_unique); wrong functions in DictSet/OdTableWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-clear-nodes-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_clear_nodes"]
    statement := "For every od: it has no table and an empty list first; then the keys of the old nodes are let go one by one, first to last; then od_state counts one more, on what the finalizers left."
    source := "odictobject.c:795-813", status := .proven
    prop := ``OdObj.ClearNodesBody, thm := some ``OdObj.clearNodesBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Whether a node that a loop reads next is still allocated after Python code ran is no claim (limit in OdNode.lean). Takes that the fields of an od are read as they were written (Mem), a type invariant. The statement holds for one outcome only (OdObj.clearNodes_unique); wrong functions in DictSet/OdTableWrong.lean." },
  { id := "odict-clear-nodes-list", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_clear_nodes"]
    statement := "On an od with the list l the keys of l are let go in its order, each once, whatever the finalizers do to the od, and then od_state counts one more."
    source := "odictobject.c:795-813", status := .proven
    prop := ``OdObj.ClearNodesLaw, thm := some ``OdObj.clearNodesLaw_proven
    notes := "For finalizers that leave the pointers and keys of the nodes that are still to go (Quiet): these nodes are in no list any more, so no function of the od reaches them." },
  { id := "odict-keys-equal-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_keys_equal"]
    statement := "For every two ods: the keys are compared pair by pair from the first nodes on, that of a on the left; an exception goes out; RuntimeError if the od_state of either is not what it was at the start, whatever the answer; false at the first two that are not equal and for lists of two lengths, true at the end of both."
    source := "odictobject.c:819-863", status := .proven
    prop := ``OdObj.KeysEqualBody, thm := some ``OdObj.keysEqualBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Whether a node that a loop reads next is still allocated after Python code ran is no claim (limit in OdNode.lean). The statement holds for one outcome only (OdObj.keysEqual_unique); wrong functions in DictSet/OdTableWrong.lean. In the difftest no callback changes an od, so the RuntimeError is proven but not tested." },
  { id := "odict-keys-equal-lists", pyFile := "Objects/odictobject.c",
    pyFns := ["_odict_keys_equal"]
    statement := "For a == that raises and changes nothing, the answer is true exactly if the two lists have one length and the keys at each place are equal."
    source := "doc: OrderedDict: equality tests between OrderedDict objects are order-sensitive", status := .proven
    prop := ``OdObj.KeysEqualLaw, thm := some ``OdObj.keysEqualLaw_proven
    notes := "The case of the documentation; exceptions and changes are in odict-keys-equal-any." },
  { id := "odict-ass-sub-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_mp_ass_sub"]
    statement := "For every od, key and value or NULL: od[key] = value is PyODict_SetItem, and del od[key], a NULL value, is PyODict_DelItem, each with its whole outcome."
    source := "odictobject.c:873-879", status := .proven
    prop := ``OdObj.AssSubBody, thm := some ``OdObj.assSubBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Takes that the fields of an od are read as they were written (Mem), a type invariant. The statement holds for one outcome only (OdObj.assSub_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-or-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_or"]
    statement := "For every two objects: the od is the left one if it is one, else the right one; NotImplemented if the other is neither a dict nor a frozendict; else the class of the od is called with the left operand and the new object, which is the result, is updated with the right one; exceptions go out at once."
    source := "odictobject.c:897-921", status := .proven
    prop := ``OdObj.OrBody, thm := some ``OdObj.orBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. The class is called through the object, and the update sets with the __setitem__ of the new object. The statement holds for one outcome only (OdObj.or_iff'); wrong functions in DictSet/OdRestWrong.lean." },
  { id := "odict-ior-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_inplace_or"]
    statement := "For every od and object: mutablemapping_update_arg with the object, whatever it is, whose exception goes out with what was set before; the result is the od itself."
    source := "odictobject.c:924-930", status := .proven
    prop := ``OdObj.IorBody, thm := some ``OdObj.iorBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. The statement holds for one outcome only (OdObj.ior_iff); wrong functions in DictSet/OdRestWrong.lean. __setitem__ of a subclass is called, as in odict-update-arg-any." },
  { id := "odict-fromkeys-any", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_fromkeys_impl"]
    statement := "For every class, iterable and value: the class is called first, then the iterator is made, then d[key] = value for each key as it comes, with the __setitem__ of the class; the result is the object that the class gave; exceptions go out at once."
    source := "odictobject.c:958-962, dictobject.c:3417-3600", status := .proven
    prop := ``OdObj.FromKeysBody, thm := some ``OdObj.fromKeysBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Mirrors _PyDict_FromKeys for an object that is not an exact dict or a frozendict; if a subclass gives one of these, what follows is a function of dictobject.c that is not described here. The statement holds for one outcome only (OdObj.fromKeys_iff); wrong functions in DictSet/OdRestWrong.lean." },
  { id := "odict-sizeof-any", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict___sizeof___impl"]
    statement := "For every od: the size of the dict, 8 bytes for each place of od_fast_nodes, and, if the list is not empty, 32 bytes for each item of the dict; nothing changes."
    source := "odictobject.c:970-979", status := .proven
    prop := ``OdObj.SizeofBody, thm := some ``OdObj.sizeofBody_proven
    notes := "The sizes are those of a 64-bit machine. _PyDict_SizeOf_LockHeld is a function of the state here; the difftest computes it. The statement holds for one outcome only (OdObj.sizeof_iff); wrong functions in DictSet/OdRestWrong.lean. No method of a subclass is called." },
  { id := "odict-reduce-any", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict___reduce___impl"]
    statement := "For every od: its state (_PyObject_GetState), then od.items() through the object, then its iterator, each exception going out at once; the result is (type(od), (), state, None, iterator)."
    source := "odictobject.c:989-1022", status := .proven
    prop := ``OdObj.ReduceBody, thm := some ``OdObj.reduceBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. __getstate__ and items of a subclass are called. The MemoryErrors of the tuples are not in the model. The statement holds for one outcome only (OdObj.reduce_iff); wrong functions in DictSet/OdRestWrong.lean." },
  { id := "odict-setdefault-any", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_setdefault_impl"]
    statement := "For every od, key and default: for an exact OrderedDict the value of the dict, or PyODict_SetItem_LockHeld and the default; for a subclass key in od, and then od[key], or od[key] = default and the default, all through the object. Exceptions go out at once."
    source := "odictobject.c:1041-1075", status := .proven
    prop := ``OdObj.SetdefaultBody, thm := some ``OdObj.setdefaultBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. For a subclass __contains__, __getitem__ and __setitem__ of the class are called; for an exact od hash is called again when the item is set. The statement holds for one outcome only (OdObj.setdefault_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-pop-any", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_pop_impl"]
    statement := "For every od, key and default or none: hash(key) once, whose exception goes out, also for an empty od; then the outcome of _odict_popkey_hash with this hash and default."
    source := "odictobject.c:1131-1139", status := .proven
    prop := ``OdObj.PopBody, thm := some ``OdObj.popBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. No method of a subclass is called. The statement holds for one outcome only (OdObj.pop_iff); wrong functions in DictSet/OdRestWrong.lean. For a node without an entry see odict-popkey-any. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-clear-any", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_clear_impl"]
    statement := "For every od: the dict is cleared, with what the finalizers of its items do; then _odict_clear_nodes on what they left; None."
    source := "odictobject.c:1222-1228", status := .proven
    prop := ``OdObj.ClearBody, thm := some ``OdObj.clearBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Whether a node that a loop reads next is still allocated after Python code ran is no claim (limit in OdNode.lean). Takes that the fields of an od are read as they were written (Mem), a type invariant. No method of a subclass is called. The statement holds for one outcome only (OdObj.clear_iff); wrong functions in DictSet/OdRestWrong.lean." },
  { id := "odict-copy-any", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_copy_impl"]
    statement := "For every od: the new object is PyODict_New for an exact OrderedDict and type(od)() for a subclass; each key from the first node on is set in it, for an exact od with the value of the dict, or KeyError, and the stored hash, for a subclass with od[key] and new[key] = value; after each key RuntimeError if od_state of the od has changed; exceptions go out at once."
    source := "odictobject.c:1241-1303", status := .proven
    prop := ``OdObj.CopyBody, thm := some ``OdObj.copyBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean). __getitem__ of the class and __setitem__ of the new object are called for a subclass. The statement holds for one outcome only (OdObj.copy_iff); wrong functions in DictSet/OdRestWrong.lean. In the difftest no callback changes an od, so the RuntimeError is proven but not tested." },
  { id := "odict-iter-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_iter", "odict_reversed"]
    statement := "For every od: iter(od) is a new iterator over keys, without a pair, whose current key is that of the first node, reversed(od) one whose current key is that of the last node, both with the size and the od_state of the od; the MemoryError goes out."
    source := "odictobject.c:1550-1553, 1318-1322", status := .proven
    prop := ``OdObj.OdictIterBody, thm := some ``OdObj.odictIterBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Each function has a statement with its fields and its node. The statement holds for one outcome only (OdObj.odictIter_iff, odictReversed_iff); wrong functions in DictSet/OdRestWrong.lean. No method of a subclass is called." },
  { id := "odict-move-to-end-any", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_move_to_end_impl"]
    statement := "For every od, key and last: KeyError(key) for an empty list, without hash; nothing if the last node, or the first one for a false last, has this very key object; else the node of the key, whose exception goes out, KeyError(key) if there is none; nothing if it is at that end; else it is taken out of the list and put there. None."
    source := "odictobject.c:1340-1373", status := .proven
    prop := ``OdObj.MoveBody, thm := some ``OdObj.moveBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Takes that the fields of an od are read as they were written (Mem), a type invariant. A list with a first node has a last one, a type invariant. The statement holds for one outcome only (OdObj.move_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean). No method of a subclass is called." },
  { id := "odict-repr-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_repr"]
    statement := "For every od: Name() without items; '...' if its repr runs already, and an exception of that test goes out; else Name(, the repr of a dict made of it, and ). The mark that its repr runs is taken away after a result and after an exception."
    source := "odictobject.c:1439-1466", status := .proven
    prop := ``OdObj.ReprBody, thm := some ``OdObj.reprBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. PyDict_Copy and the repr of the dict are operations; for an od the first goes through keys() and od[key] (dict_merge), which the difftest computes. The MemoryError of the text is not in the model. The statement holds for one outcome only (OdObj.repr_iff); wrong functions in DictSet/OdRestWrong.lean." },
  { id := "odict-richcompare-lock-held-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_richcompare_lock_held"]
    statement := "For every two objects and operator: NotImplemented, with nothing called, for any operator but == and !=, if the left is no od, and if the right is neither a dict nor a frozendict; else the comparison as dicts, whose exception goes out; it is the answer if the right is no od or if it says different; else the answer is that of _odict_keys_equal."
    source := "odictobject.c:1504-1535", status := .proven
    prop := ``OdObj.CmpBody, thm := some ``OdObj.cmpBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. No method of a subclass is called. The statement holds for one outcome only (OdObj.cmp_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop of a callee reads next is still allocated after Python code ran is no claim (limit in OdNode.lean)." },
  { id := "odict-richcompare-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_richcompare"]
    statement := "For every two objects and operator: the outcome of odict_richcompare_lock_held between taking the locks of both and giving them back, also after an exception."
    source := "odictobject.c:1538-1545", status := .proven
    prop := ``OdObj.RichcompareBody, thm := some ``OdObj.richcompareBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. The locks do nothing in the default build. The statement holds for one outcome only (OdObj.richcompare_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop of a callee reads next is still allocated after Python code ran is no claim (limit in OdNode.lean)." },
  { id := "odict-init-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_init"]
    statement := "For every od, arguments and keyword arguments: TypeError('expected at most 1 argument, got n') for more than one, before anything is set; else the outcome of mutablemapping_update, called directly."
    source := "odictobject.c:1558-1579", status := .proven
    prop := ``OdObj.InitBody, thm := some ``OdObj.initBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. An update method of a subclass is not called, its __setitem__ is. The statement holds for one outcome only (OdObj.init_iff); wrong functions in DictSet/OdRestWrong.lean. The arguments are a tuple, so PyObject_Length (:1561-1564) does not fail." },
  { id := "odict-new-any", pyFile := "Objects/odictobject.c",
    pyFns := ["PyODict_New"]
    statement := "For every state: the object that the allocator gives for the type OrderedDict, with no node, no table, od_state 0 and an empty dict, or its MemoryError; no __new__ and no __init__ is called."
    source := "odictobject.c:1631-1634, dictobject.c:5314-5354", status := .proven
    prop := ``OdObj.NewOdBody, thm := some ``OdObj.newOdBody_proven
    notes := "The allocator is any function of the state. Reference counts and GC tracking are not in the model. The statement holds for one outcome only (OdObj.newOd_iff); wrong functions in DictSet/OdRestWrong.lean." },
  { id := "odict-setitem-known-hash-any", pyFile := "Objects/odictobject.c",
    pyFns := ["_PyODict_SetItem_KnownHash_LockHeld"]
    statement := "For every od, key, value and hash: the dict gets the item first, whose exception goes out; then _odict_add_new_node; if that raises, the key is deleted from the dict and the exception goes out, or that of the deletion with the first as its __context__."
    source := "odictobject.c:1637-1652", status := .proven
    prop := ``OdObj.SetKnownBody, thm := some ``OdObj.setKnownBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. So a value that the key had before the call is lost if _odict_add_new_node raises, as the body says. The statement holds for one outcome only (OdObj.setKnown_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-setitem-lock-held-any", pyFile := "Objects/odictobject.c",
    pyFns := ["PyODict_SetItem_LockHeld"]
    statement := "For every od, key and value: hash(key) once, whose exception goes out with nothing done; else the outcome of _PyODict_SetItem_KnownHash_LockHeld with this hash."
    source := "odictobject.c:1656-1664", status := .proven
    prop := ``OdObj.SetItemLockedBody, thm := some ``OdObj.setItemLockedBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. The statement holds for one outcome only (OdObj.setItemLocked_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-setitem-any", pyFile := "Objects/odictobject.c",
    pyFns := ["PyODict_SetItem"]
    statement := "For every od, key and value: the outcome of PyODict_SetItem_LockHeld between taking the lock of the od and giving it back, also after an exception."
    source := "odictobject.c:1667-1674", status := .proven
    prop := ``OdObj.SetItemBody, thm := some ``OdObj.setItemBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. The lock does nothing in the default build. The statement holds for one outcome only (OdObj.setItem_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-delitem-lock-held-any", pyFile := "Objects/odictobject.c",
    pyFns := ["PyODict_DelItem_LockHeld"]
    statement := "For every od and key: hash(key) once; then the node of the key goes, no error if there is none; then the key goes from the dict, whose KeyError it is for a key that is not there. An exception goes out before the next step."
    source := "odictobject.c:1677-1688", status := .proven
    prop := ``OdObj.DelItemLockedBody, thm := some ``OdObj.delItemLockedBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Takes that the fields of an od are read as they were written (Mem), a type invariant. The statement holds for one outcome only (OdObj.delItemLocked_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-delitem-any", pyFile := "Objects/odictobject.c",
    pyFns := ["PyODict_DelItem"]
    statement := "For every od and key: the outcome of PyODict_DelItem_LockHeld between taking the lock of the od and giving it back, also after an exception."
    source := "odictobject.c:1691-1698", status := .proven
    prop := ``OdObj.DelItemBody, thm := some ``OdObj.delItemBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. Takes that the fields of an od are read as they were written (Mem), a type invariant. The lock does nothing in the default build. The statement holds for one outcome only (OdObj.delItem_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-iternext-lock-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odictiter_iternext"]
    statement := "For every iterator: the outcome of odictiter_iternext_lock_held between taking the lock of the iterator and giving it back, also after an exception."
    source := "odictobject.c:1866-1873", status := .proven
    prop := ``OdObj.IternextLockBody, thm := some ``OdObj.iternextLockBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. The lock does nothing in the default build. Limits as in odict-iternext-any. The statement holds for one outcome only (OdObj.iternextLock_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-iter-reduce-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odictiter_reduce"]
    statement := "For every iterator: a copy is stepped to its end, so the iterator is not moved, and gives a list; a StopIteration that a key raises is an end too, any other exception goes out; then the builtin iter is looked up; the result is (iter, (list,))."
    source := "odictobject.c:1881-1898, listobject.c:1338-1359", status := .proven
    prop := ``OdObj.IterReduceBody, thm := some ``OdObj.iterReduceBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. The MemoryErrors of the list and the tuples are not in the model. Limits as in odict-iternext-any. The statement holds for one outcome only (OdObj.iterReduce_iff); wrong functions in DictSet/OdRestWrong.lean. Whether a node that a loop, also of a callee, reads next is still allocated after Python code ran, and whether an index is less than od_fast_nodes_size, are no claims (limits in OdNode.lean)." },
  { id := "odict-iter-new-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odictiter_new"]
    statement := "For every od and kind: for items first the pair (None, None), whose MemoryError goes out, none for the others; then the object; it has the od, the kind, the key of the first node, or of the last one if reversed, none for an empty list, and the size and the od_state of the od."
    source := "odictobject.c:1939-1968", status := .proven
    prop := ``OdObj.IterNewBody, thm := some ``OdObj.iterNewBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. GC tracking is not in the model. The statement holds for one outcome only (OdObj.iterNew_iff); wrong functions in DictSet/OdRestWrong.lean." },
  { id := "odict-view-iter-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odictkeys_iter", "odictkeys_reversed", "odictitems_iter", "odictitems_reversed", "odictvalues_iter", "odictvalues_reversed"]
    statement := "For each of the six functions and every view: None if the view has no dict; else the outcome of odictiter_new for the od of the view and the kind of this function: keys, items or values, forwards or backwards."
    source := "odictobject.c:1973-1992, 2042-2061, 2111-2130", status := .proven
    prop := ``OdObj.ViewIterBody, thm := some ``OdObj.viewIterBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. A conjunct for each function with its own kind. The wrong functions, another direction, another kind, None for a view with a dict, are refuted for each of the six. The statement holds for one outcome only (OdObj.viewIter_iff); wrong functions in DictSet/OdRestWrong.lean." },
  { id := "odict-view-new-any", pyFile := "Objects/odictobject.c",
    pyFns := ["odictkeys_new", "odictitems_new", "odictvalues_new"]
    statement := "For each of the three functions and every od: a new view of the type odict_keys, odict_items or odict_values whose dict is the od itself, or the MemoryError; TypeError with the name of the type for an object that is no dict."
    source := "odictobject.c:2034-2037, 2103-2106, 2172-2175, dictobject.c:6434-6454", status := .proven
    prop := ``OdObj.ViewNewOdBody, thm := some ``OdObj.viewNewOdBody_proven
    notes := "_PyDictView_New is mirrored too. An od is always a dict, so the TypeError does not come from these callers. A conjunct for each function with its own type; the wrong functions are refuted for each of the three. The statement holds for one outcome only (OdObj.viewNew_iff); wrong functions in DictSet/OdRestWrong.lean. No method of a subclass is called." },
  { id := "odict-add-pairs-any", pyFile := "Objects/odictobject.c",
    pyFns := ["mutablemapping_add_pairs"]
    statement := "For every two objects: iter(pairs), and for each item its iterator and three steps of it, ValueError with one of three texts if it does not have exactly two items, then self[key] = value before the next item is asked for. Exceptions go out at once, with what was set before."
    source := "odictobject.c:2222-2281", status := .proven
    prop := ``OdObj.AddPairsBody, thm := some ``OdObj.addPairsBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. __setitem__ of a subclass is called. The statement holds for one outcome only (OdObj.addPairs_iff); wrong functions in DictSet/OdRestWrong.lean." },
  { id := "odict-update-arg-any", pyFile := "Objects/odictobject.c",
    pyFns := ["mutablemapping_update_arg"]
    statement := "For every two objects: an exact dict or frozendict gives a list of its items; else with an attribute keys, for each key of keys() self[key] = arg[key], before the next key; else with an attribute items the pairs of items(); else the pairs of arg itself. Exceptions go out at once, with what was set before."
    source := "odictobject.c:2284-2344", status := .proven
    prop := ``OdObj.UpdateArgBody, thm := some ``OdObj.updateArgBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. __setitem__ of a subclass is called; an od is no exact dict, so its keys and __getitem__ are. The statement holds for one outcome only (OdObj.updateArg_iff); wrong functions in DictSet/OdRestWrong.lean." },
  { id := "odict-update-any", pyFile := "Objects/odictobject.c",
    pyFns := ["mutablemapping_update"]
    statement := "For every od, arguments and keyword arguments: TypeError with their number for more than one argument, before anything is set; else mutablemapping_update_arg for the argument, if there is one, and only then the items of the keyword arguments, if there are any; None. Exceptions go out at once."
    source := "odictobject.c:2347-2383", status := .proven
    prop := ``OdObj.UpdateBody, thm := some ``OdObj.updateBody_proven
    notes := "Any type of key, any dict and any state; every callback and finalizer can raise and change anything. The statement holds for one outcome only (OdObj.update_iff); wrong functions in DictSet/OdRestWrong.lean. __setitem__ of a subclass is called, through mutablemapping_add_pairs and mutablemapping_update_arg." },
  { id := "odict-order-set", pyFile := "Objects/odictobject.c",
    pyFns := ["PyODict_SetItem", "OrderedDict_setdefault_impl"]
    statement := "For every od in step with the pairs l: od[k] = v for a key equal to one of the od leaves the pair in its place with the key object that is there and gives it the value v; for a new key the pair (k, v) is the last one. od.setdefault(k, v) gives the value that is there and changes nothing; for a new key it gives v and (k, v) is the last pair. No other od or dict changes."
    source := "docs: 'If a new entry overwrites an existing entry, the original insertion position is left unchanged'; odictobject.c:1637-1674, 1041-1075", status := .proven
    prop := ``OdObj.Order.SetOrder, thm := some ``OdObj.Order.setOrder_proven
    notes := "An od is 'in step with the pairs l' (Od, OdOrder/Core.lean) if its list of nodes has the keys of l in this order, its dict exactly the pairs of l, and the hashes and od_fast_nodes fit: this holds for a new od and after every operation of these laws. Limits, OdOrder/World.lean: an exact OrderedDict; == of keys is an equivalence that raises nothing and changes nothing, and the hash agrees with it (what the documentation asks of keys); no allocation fails; default build. The values, their ==, the order in which a lookup meets the entries and when the dict gets a new keys object are arbitrary. Wrong functions refuted in Lean (set_wrong): the key goes to the end; the old value stays; the new key object is taken. Together with OdOrder/Wrong.lean od_unique (an od is in step with one list of pairs) the result is fixed; the hypotheses hold for the heap that is made there. difftest/dictset_odict_order.py runs the same world against CPython." },
  { id := "odict-order-pop", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_pop_impl"]
    statement := "For every od in step with the pairs l: od.pop(k), with or without a default, for a key equal to one of the od gives its value, and exactly this pair is gone, the others in their order; after that od[k'] = v for a key k' equal to k puts (k', v) at the end. For a key that is not there it gives the default, or raises KeyError(k), and the pairs are the same."
    source := "docs: 'Deleting an entry and reinserting it will move it to the end'; odictobject.c:1131-1139, 1080-1113", status := .proven
    prop := ``OdObj.Order.PopOrder, thm := some ``OdObj.Order.popOrder_proven
    notes := "An od is 'in step with the pairs l' (Od, OdOrder/Core.lean) if its list of nodes has the keys of l in this order, its dict exactly the pairs of l, and the hashes and od_fast_nodes fit: this holds for a new od and after every operation of these laws. Limits, OdOrder/World.lean: an exact OrderedDict; == of keys is an equivalence that raises nothing and changes nothing, and the hash agrees with it (what the documentation asks of keys); no allocation fails; default build. The values, their ==, the order in which a lookup meets the entries and when the dict gets a new keys object are arbitrary. Wrong functions refuted in Lean (pop_wrong): one that only reads the value; one that gives the default; one that takes the last pair. Together with OdOrder/Wrong.lean od_unique (an od is in step with one list of pairs) the result is fixed; the hypotheses hold for the heap that is made there. difftest/dictset_odict_order.py runs the same world against CPython." },
  { id := "odict-order-move", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_move_to_end_impl"]
    statement := "For every od in step with the pairs l: od.move_to_end(k, last) for a key equal to one of the od gives None, and this pair, with its key object and value, is the last one, or the first one if last is false; the others keep their order. For a key that is not there, also in an empty od, KeyError(k), and the pairs are the same."
    source := "docs of move_to_end; odictobject.c:1340-1373", status := .proven
    prop := ``OdObj.Order.MoveOrder, thm := some ``OdObj.Order.moveOrder_proven
    notes := "An od is 'in step with the pairs l' (Od, OdOrder/Core.lean) if its list of nodes has the keys of l in this order, its dict exactly the pairs of l, and the hashes and od_fast_nodes fit: this holds for a new od and after every operation of these laws. Limits, OdOrder/World.lean: an exact OrderedDict; == of keys is an equivalence that raises nothing and changes nothing, and the hash agrees with it (what the documentation asks of keys); no allocation fails; default build. The values, their ==, the order in which a lookup meets the entries and when the dict gets a new keys object are arbitrary. Wrong functions refuted in Lean (move_wrong): last ignored; last negated; nothing moves; pop and an assignment, which puts another key object into the od. Together with OdOrder/Wrong.lean od_unique (an od is in step with one list of pairs) the result is fixed; the hypotheses hold for the heap that is made there. difftest/dictset_odict_order.py runs the same world against CPython." },
  { id := "odict-order-update", pyFile := "Objects/odictobject.c",
    pyFns := ["mutablemapping_update", "mutablemapping_update_arg", "mutablemapping_add_pairs"]
    statement := "For every od in step with the pairs l and a list of pairs ms, a dict with the items ms, or another od in step with ms: od.update(it) gives None; the keys are those of l in their order, then the keys of ms that are equal to none of them, each at its first place in ms; the value of a key is that of the last pair of ms with an equal key, or else the one it had. The argument and all other ods and dicts have the pairs that they had."
    source := "law of ordered insertion; odictobject.c:2222-2383", status := .proven
    prop := ``OdObj.Order.UpdateOrder, thm := some ``OdObj.Order.updateOrder_proven
    notes := "An od is 'in step with the pairs l' (Od, OdOrder/Core.lean) if its list of nodes has the keys of l in this order, its dict exactly the pairs of l, and the hashes and od_fast_nodes fit: this holds for a new od and after every operation of these laws. Limits, OdOrder/World.lean: an exact OrderedDict; == of keys is an equivalence that raises nothing and changes nothing, and the hash agrees with it (what the documentation asks of keys); no allocation fails; default build. The values, their ==, the order in which a lookup meets the entries and when the dict gets a new keys object are arbitrary. One positional argument, no keyword arguments, and not the od itself. The pairs of the list are tuples of two. Wrong functions refuted in Lean (update_wrong): the pairs backwards; a value that is there stays; an updated key goes to the end. Together with OdOrder/Wrong.lean od_unique (an od is in step with one list of pairs) the result is fixed; the hypotheses hold for the heap that is made there. difftest/dictset_odict_order.py runs the same world against CPython." },
  { id := "odict-order-copy", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict_copy_impl"]
    statement := "For every od in step with the pairs l: od.copy() is a new OrderedDict, at an address that no object had, in step with the same pairs, the same objects, in the same order, and od == od.copy() is true. The od and all others have the pairs that they had."
    source := "law of copies; odictobject.c:1241-1303", status := .proven
    prop := ``OdObj.Order.CopyOrder, thm := some ``OdObj.Order.copyOrder_proven
    notes := "An od is 'in step with the pairs l' (Od, OdOrder/Core.lean) if its list of nodes has the keys of l in this order, its dict exactly the pairs of l, and the hashes and od_fast_nodes fit: this holds for a new od and after every operation of these laws. Limits, OdOrder/World.lean: an exact OrderedDict; == of keys is an equivalence that raises nothing and changes nothing, and the hash agrees with it (what the documentation asks of keys); no allocation fails; default build. The values, their ==, the order in which a lookup meets the entries and when the dict gets a new keys object are arbitrary. Wrong functions refuted in Lean (copy_wrong): the od itself; an empty od; an od filled from the end. Together with OdOrder/Wrong.lean od_unique (an od is in step with one list of pairs) the result is fixed; the hypotheses hold for the heap that is made there. difftest/dictset_odict_order.py runs the same world against CPython." },
  { id := "odict-order-reduce", pyFile := "Objects/odictobject.c",
    pyFns := ["OrderedDict___reduce___impl"]
    statement := "For every od in step with the pairs l, without instance attributes: od.__reduce__() is (OrderedDict, (), None, None, it), and what copy._reconstruct makes from it (cls(), then y[key] = value for each pair of it) is a new OrderedDict in step with the same pairs in the same order; == with the od is true."
    source := "law of copy and pickle; odictobject.c:989-1022; Lib/copy.py:246-287", status := .proven
    prop := ``OdObj.Order.ReduceOrder, thm := some ``OdObj.Order.reduceOrder_proven
    notes := "An od is 'in step with the pairs l' (Od, OdOrder/Core.lean) if its list of nodes has the keys of l in this order, its dict exactly the pairs of l, and the hashes and od_fast_nodes fit: this holds for a new od and after every operation of these laws. Limits, OdOrder/World.lean: an exact OrderedDict; == of keys is an equivalence that raises nothing and changes nothing, and the hash agrees with it (what the documentation asks of keys); no allocation fails; default build. The values, their ==, the order in which a lookup meets the entries and when the dict gets a new keys object are arbitrary. The state that __reduce__ gets from _PyObject_GetState is None here, as for an od without a __dict__ entry. pickle makes the same calls with copies of the keys and values. Wrong functions refuted in Lean (reduce_wrong): the items backwards; the keys instead of the items; the class dict. Together with OdOrder/Wrong.lean od_unique (an od is in step with one list of pairs) the result is fixed; the hypotheses hold for the heap that is made there. difftest/dictset_odict_order.py runs the same world against CPython." },
  { id := "odict-order-eq", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_richcompare", "odict_richcompare_lock_held", "_odict_keys_equal"]
    statement := "For every od in step with the pairs l: == with another od in step with m, or itself, is true exactly if they are equal as dicts (as many pairs, and for each key an equal one with an equal value) and the keys at the same places are equal; with the same pairs in any order exactly if the order is the same. == with a dict of the items m is equality as dicts, so with the same pairs it is true in any order. != is the opposite. Nothing changes."
    source := "docs: 'Equality tests between OrderedDict objects are order-sensitive ... between OrderedDict objects and other Mapping objects are order-insensitive like regular dictionaries'; odictobject.c:819-863, 1504-1545; dict_equal_lock_held, dictobject.c:4622-4681", status := .proven
    prop := ``OdObj.Order.EqOrder, thm := some ``OdObj.Order.eqOrder_proven
    notes := "An od is 'in step with the pairs l' (Od, OdOrder/Core.lean) if its list of nodes has the keys of l in this order, its dict exactly the pairs of l, and the hashes and od_fast_nodes fit: this holds for a new od and after every operation of these laws. Limits, OdOrder/World.lean: an exact OrderedDict; == of keys is an equivalence that raises nothing and changes nothing, and the hash agrees with it (what the documentation asks of keys); no allocation fails; default build. The values, their ==, the order in which a lookup meets the entries and when the dict gets a new keys object are arbitrary. == of values raises nothing and changes nothing. Wrong functions refuted in Lean (eq_wrong): equality as dicts for two ods; equality of the lists of items for an od and a dict; identity. Together with OdOrder/Wrong.lean od_unique (an od is in step with one list of pairs) the result is fixed; the hypotheses hold for the heap that is made there. difftest/dictset_odict_order.py runs the same world against CPython." },
  { id := "odict-order-reversed", pyFile := "Objects/odictobject.c",
    pyFns := ["odict_iter", "odict_reversed", "odictkeys_iter", "odictkeys_reversed", "odictitems_iter", "odictitems_reversed", "odictvalues_iter", "odictvalues_reversed", "odictiter_iternext"]
    statement := "For every od in step with the pairs m that nothing changes meanwhile: list(od) are the keys in the order of the pairs, each once, and list(reversed(od)) are the same objects backwards; so for keys(), items() and values(). The od is in step with the same pairs afterwards."
    source := "docs: 'items(), keys(), and values() ... support reverse iteration using reversed()'; odictobject.c:1318-1322, 1550-1553, 1740-2130", status := .proven
    prop := ``OdObj.Order.ReversedOrder, thm := some ``OdObj.Order.reversedOrder_proven
    notes := "An od is 'in step with the pairs l' (Od, OdOrder/Core.lean) if its list of nodes has the keys of l in this order, its dict exactly the pairs of l, and the hashes and od_fast_nodes fit: this holds for a new od and after every operation of these laws. Limits, OdOrder/World.lean: an exact OrderedDict; == of keys is an equivalence that raises nothing and changes nothing, and the hash agrees with it (what the documentation asks of keys); no allocation fails; default build. The values, their ==, the order in which a lookup meets the entries and when the dict gets a new keys object are arbitrary. Wrong functions refuted in Lean (reversed_wrong): iter for both; reversed for iter; items instead of keys. Together with OdOrder/Wrong.lean od_unique (an od is in step with one list of pairs) the result is fixed; the hypotheses hold for the heap that is made there. difftest/dictset_odict_order.py runs the same world against CPython." },
  { id := "dict-reviter-len", pyFile := "Objects/dictobject.c",
    pyFns := ["dictreviter_iter_lock_held", "dictiter_len", "dictiter_new"]
    statement := "After any program of sets, deletes and next() on a reverse dict iterator, __length_hint__ fits Py_ssize_t."
    source := "invariant; forward iterator check at dictobject.c:5722", status := .proven
    prop := ``RevIterLenNonneg, thm := some ``revIterLenNonneg_proven
    notes := "False on 3.14.7, where a reverse iterator had no di->len == 0 test and len went negative (gh-158254); 3.15.2 has the test at :6273." },
  { id := "set-frozenset-hash-order-free", pyFile := "Objects/setobject.c",
    pyFns := []
    statement := "Two tables whose slots are a permutation of each other, with the same mask, fill and used, have the same frozenset hash."
    source := "setobject.c:979-987: a frozenset hash should be independent of order", status := .proven
    prop := ``FrozensetHashOrderFree, thm := some ``frozensetHashOrderFree_proven },
  { id := "set-frozenset-hash-active", pyFile := "Objects/setobject.c",
    pyFns := ["frozenset_hash_impl", "_shuffle_bits"]
    statement := "For a table with the counts it keeps, whatever NULLs and dummies it holds, the frozenset hash is a function of the stored hashes of the active entries alone: the corrections for NULL and dummy slots cancel exactly."
    source := "setobject.c:979-998: the final hash depends only on active entries", status := .proven
    prop := ``FrozensetHashActive, thm := some ``frozensetHashActive_proven },
  { id := "set-frozenset-hash-equal", pyFile := "Objects/setobject.c",
    pyFns := ["frozenset_hash_impl"]
    statement := "Two well-formed tables with the same active (key, hash) entries in any order have the same frozenset hash, whatever their sizes and dummies."
    source := "setobject.c:979-987", status := .proven
    prop := ``FrozensetHashEqual, thm := some ``frozensetHashEqual_proven },
  { id := "set-frozenset-hash-cached", pyFile := "Objects/setobject.c", pyFns := ["frozenset_hash"]
    statement := "frozenset_hash answers a stored hash without looking at the table, and otherwise computes the hash, stores it, and answers the same next time."
    source := "setobject.c:1014-1027", status := .proven
    prop := ``FrozensetHashCached, thm := some ``frozensetHashCached_proven },
  { id := "set-frozenset-hash-not-minus-one", pyFile := "Objects/setobject.c",
    pyFns := []
    statement := "The frozenset hash is never -1, the error value of tp_hash."
    source := "setobject.c:1007-1009", status := .proven
    prop := ``FrozensetHashNotMinusOne, thm := some ``frozensetHashNotMinusOne_proven },
  { id := "set-new-size-minimal", pyFile := "Objects/setobject.c", pyFns := []
    statement := "For minused < 2**63, set_table_resize asks for the smallest table of at least 8 slots above minused."
    source := "setobject.c:495: Find the smallest table size > minused", status := .proven
    prop := ``SetNewSizeMinimal, thm := some ``setNewSizeMinimal_proven
    notes := "Hypothesis: minused is a Py_ssize_t; line 315 notes the largest size is PY_SSIZE_T_MAX + 1." },
  { id := "set-clear-empties", pyFile := "Objects/setobject.c",
    pyFns := []
    statement := "After clearing, the table holds no entries, and used is 0 unless the set was already empty."
    source := "set.clear docstring", status := .proven
    prop := ``SetClearEmpties, thm := some ``setClearEmpties_proven },
  { id := "set-iter-len", pyFile := "Objects/setobject.c",
    pyFns := ["setiter_iternext", "setiter_len", "set_iter"]
    statement := "After any program of add, discard and next() on a set iterator, __length_hint__ is not negative."
    source := "PEP 424; PyObject_LengthHint rejects a negative hint", status := .refuted
    prop := ``SetIterLenNonneg, thm := some ``setIterLenNonneg_refuted
    bug := some "dictset-setiter-negative-length-hint" },
  { id := "dict-pop-body", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_Pop_KnownHash", "pop_lock_held", "PyDict_Pop", "PyDict_PopString",
      "dict_pop_default", "_PyDict_Pop", "dict_pop_impl"]
    statement := "For every key protocol, including a hash that raises or changes the dict and an __eq__ that raises or changes it: pop on an empty dict answers not found before hashing; a failed hash is dict_unhashable_type's exception in the state __hash__ left; after the hash an empty dict is tested again; a failed lookup is the result in the state __eq__ left; a slot with no value (a shared key this split dict lacks) is not found and nothing is deleted; a value is removed by delitem_common and returned. dict.pop turns not found into the default or KeyError(key); PyDict_PopString fails, untouched, when the key cannot be made."
    source := "Doc/c-api/dict.rst PyDict_Pop; dict.pop docstring; dictobject.c:3232-3361, :4947-4951", status := .proven
    prop := ``PopBody, thm := some ``popBody_proven },
  { id := "dict-setdefaultref-no-crash", pyFile := "Objects/dictobject.c", pyFns := ["PyDict_SetDefaultRef"]
    statement := "For every key type keeping the hash/eq contract, PyDict_SetDefaultRef on a fresh instance __dict__ never dereferences NULL."
    source := "invariant: no crash", status := .refuted
    prop := ``PyDictSetDefaultRefNoCrash, thm := some ``pyDictSetDefaultRefNoCrash_refuted
    bug := some "dictset-setdefault-split-null"
    notes := "The defect of dict-setdefault-no-crash through the C API entry point, which passes incref_result 1 and a result pointer. Checked on 3.15.2 with _testcapi.dict_setdefaultref: SIGSEGV." },
  { id := "dict-setdefault-c-contract", pyFile := "Objects/dictobject.c", pyFns := ["PyDict_SetDefault"]
    statement := "For every key type keeping the hash/eq contract, PyDict_SetDefault on a fresh instance __dict__ returns a value, or NULL with an exception set, never NULL without one."
    source := "Doc/c-api/dict.rst PyDict_SetDefault", status := .refuted
    prop := ``PyDictSetDefaultContract, thm := some ``pyDictSetDefaultContract_refuted
    bug := some "dictset-setdefault-split-null"
    notes := "Same branch, with incref_result 0: NULL is returned and no exception is set. Checked on 3.15.2 with _testcapi.dict_setdefault: SystemError, returned NULL without setting an exception." },
  { id := "dict-mergefromseq2-keeps-absent", pyFile := "Objects/dictobject.c",
    pyFns := ["PyDict_MergeFromSeq2", "dict_merge_from_seq2"]
    statement := "For every key type keeping the hash/eq contract, PyDict_MergeFromSeq2(d, [(key, v)], 0) on a fresh instance __dict__ that does not hold key leaves key in d."
    source := "Doc/c-api/dict.rst PyDict_MergeFromSeq2: if override is false, existing pairs are kept (new keys are added)", status := .refuted
    prop := ``MergeSeq2KeepsAbsent, thm := some ``mergeSeq2KeepsAbsent_refuted
    bug := some "dictset-setdefault-split-null"
    notes := "Same branch, with result NULL: the pair is reported present and dropped. Checked on 3.15.2 with _testlimitedcapi.dict_mergefromseq2: the key is not in the dict afterwards." },
  { id := "dict-copy-body", pyFile := "Objects/dictobject.c",
    pyFns := ["dict_copy_impl", "copy_values", "copy_lock_held_untracked", "PyDict_Copy",
      "anydict_copy_untracked", "_PyDict_CopyAsDict", "frozendict_copy_impl"]
    statement := "For every key protocol: PyDict_Copy refuses what is not a dict, a frozendict included; the copy is a frozendict exactly when asked, which anydict_copy_untracked does for a frozendict and _PyDict_CopyAsDict never does; an empty source gives an empty object, a split one the same shared keys with copied values, a combined one with at most a third deleted and dict_iter as tp_iter a clone, both iterating as the source does with no callback run, and anything else dict_merge(copy, o, 1) by the route tp_iter decides; frozendict.copy of an exact frozendict is the object itself."
    source := "dict.copy and frozendict.copy docstrings; dictobject.c:4404-4602, :8520-8535", status := .proven
    prop := ``CopyBody, thm := some ``copyBody_proven },
  { id := "dict-copy-refines", pyFile := "Objects/dictobject.c", pyFns := ["copy_lock_held_untracked"]
    statement := "For an honest key protocol, a copy of a well-formed dict whose type keeps dict_iter is a new well-formed dict or frozendict, as asked, with the identity it was given and the same pairs in the same order, on all three routes; the one failure is MemoryError."
    source := "dict.copy docstring: a shallow copy", status := .proven
    prop := ``CopyRefines, thm := some ``copyRefines_proven },
  { id := "dict-or-body", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_Or", "frozendict_or", "_PyDict_IOr"]
    statement := "For every key protocol and right operand: | is NotImplemented unless both operands are dicts or frozendicts, and otherwise copies self with anydict_copy_untracked and updates the copy from other, a failure of either being the result; frozendict_or gives back other itself for an empty exact frozendict self and an exact frozendict other, and self itself for an exact empty dict or frozendict other, and otherwise is _PyDict_Or; |= updates self in place and returns it."
    source := "PEP 584, PEP 814; dictobject.c:5150-5198", status := .proven
    prop := ``OrBody, thm := some ``orBody_proven },
  { id := "dict-or-refines", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_Or", "anydict_copy_untracked"]
    statement := "For an honest key protocol and two well-formed exact dicts or frozendicts, self | other is a new well-formed object, a frozendict exactly when self is, holding self's pairs updated in order by other's, or MemoryError; so the shortcuts of frozendict_or give the pairs the general path gives."
    source := "PEP 584: d1 | d2 is d1.copy() updated by d2", status := .proven
    prop := ``OrRefines, thm := some ``orRefines_proven },
  { id := "dict-update-body", pyFile := "Objects/dictobject.c", pyFns := ["dict_update_common", "dict_update"]
    statement := "For every key protocol and argument, dict.update with two positional arguments raises the TypeError of PyArg_UnpackTuple and changes nothing; with one it runs dict_update_arg, whose failure is the result and stops the keywords; then keywords that are not all strings raise TypeError('keywords must be strings') in the state the argument left, and string keywords are merged with override 1."
    source := "dict.update docstring; dictobject.c:4007-4039", status := .proven
    prop := ``UpdateBody, thm := some ``updateBody_proven },
  { id := "dict-merge-api-body", pyFile := "Objects/dictobject.c",
    pyFns := ["PyDict_Update", "PyDict_Merge", "_PyDict_MergeUniq", "PyDict_MergeFromSeq2",
      "dict_merge_from_seq2"]
    statement := "For every key protocol: PyDict_Merge with any non-zero override, 2 included, is PyDict_Update, so only _PyDict_MergeUniq reaches override 2, under which a key already present stops the merge with it as dupkey, while 0 skips it and 1 stores over it; PyDict_MergeFromSeq2 refuses what is not a dict, with the frozendict TypeError for one, and otherwise runs the sequence merge, whose failed PyObject_GetIter is the result."
    source := "Doc/c-api/dict.rst PyDict_Merge, PyDict_MergeFromSeq2; dictobject.c:4140-4167, :4356-4396", status := .proven
    prop := ``MergeApiBody, thm := some ``mergeApiBody_proven },
  { id := "dict-equal-body", pyFile := "Objects/dictobject.c", pyFns := ["dict_equal_lock_held", "dict_equal"]
    statement := "For every key protocol and value comparison, either of which may raise or change both dicts: different sizes at the start are unequal; each turn reads entry i and the bound of a as a is now, skipping a NULL key or value; the key is looked up in b with its stored hash, an exception being the result and no value meaning unequal; the values are compared, an exception or a no ending it and a yes going on from the state the callbacks left; past the bound the dicts are equal."
    source := "dictobject.c:4621-4692", status := .proven
    prop := ``EqualBody, thm := some ``equalBody_proven },
  { id := "dict-richcompare-body", pyFile := "Objects/dictobject.c", pyFns := ["dict_richcompare"]
    statement := "For every protocol: an operand that is not a dict or frozendict, or an operator other than == and !=, gives NotImplemented; == is dict_equal's answer and != its negation, an exception passing through."
    source := "dictobject.c:4694-4712", status := .proven
    prop := ``RichcompareBody, thm := some ``richcompareBody_proven },
  { id := "dict-equal-reads-left-live", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "a == b is True for a = {1: X, 2: 3} and b = {1: 5, 2: 4} when X == 5 clears a and answers yes: the bound of the loop is read again and found 0."
    source := "dictobject.c:4633; checked on 3.15.2", status := .proven
    prop := ``EqualReadsLeftLive, thm := some ``equalReadsLeftLive_proven
    notes := "Behaviour on record, not a bug report." },
  { id := "dict-repr-body", pyFile := "Objects/dictobject.c",
    pyFns := ["anydict_repr_impl", "dict_repr_lock_held", "dict_repr", "frozendict_repr"]
    statement := "For any repr of keys and values, which may raise and change the dict: a failed Py_ReprEnter is the result, a dict being printed is {...}, an empty one {}; otherwise each turn takes the next item by _PyDict_Next on the dict as the last repr left it and writes ', ' unless first, repr(key), ': ', repr(value), a failed repr ending it in the state it left, and the end closes the brace; a frozendict is tp_name() when empty and tp_name(...) around the same text otherwise."
    source := "dictobject.c:3641-3741, :8341-8359", status := .proven
    prop := ``ReprBody, thm := some ``reprBody_proven },
  { id := "dict-repr-quiet", pyFile := "Objects/dictobject.c", pyFns := ["anydict_repr_impl", "dict_repr"]
    statement := "repr of a dict with a combined table, when the reprs of its keys and values do not change it, is {k1: v1, k2: v2, ...} in iteration order, or {} when empty, and the dict is unchanged."
    source := "Doc/library/stdtypes.rst; dictobject.c:3657-3713", status := .proven
    prop := ``ReprQuiet, thm := some ``reprQuiet_proven
    notes := "Combined tables; a split table goes through the same loop, which dict-repr-body covers for every table." },
  { id := "dict-dict-fromkeys-body", pyFile := "Objects/dictobject.c", pyFns := ["dict_dict_fromkeys"]
    statement := "For every key protocol: a failed resize is the result; otherwise the loop takes the items of the iterable as it is now, which a key's __eq__ may change, an insertdict failure being the result in the state it left; no turn compares the iterable's size with what it was."
    source := "dictobject.c:3362-3387", status := .proven
    prop := ``DictDictFromkeysBody, thm := some ``dictDictFromkeysBody_proven },
  { id := "dict-fromkeys-shrink-unseen", pyFile := "Objects/dictobject.c", pyFns := []
    statement := "dict.fromkeys(src) while a key's __eq__ pops an item of src succeeds and leaves out the key popped."
    source := "dictobject.c:3380-3385 against :4249; checked on 3.15.2", status := .proven
    prop := ``FromkeysShrinkUnseen, thm := some ``fromkeysShrinkUnseen_proven
    notes := "Behaviour on record, not a bug report: dict.fromkeys(iter(src)) raises RuntimeError on the same program." },
  { id := "dict-fromkeys-frozen-stable", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_FromKeys", "dict_fromkeys_impl"]
    statement := "For every key type keeping the hash/eq contract: if a call of fromkeys hands a frozendict to Python code and cls() of a later call returns it, the later call does not change it."
    source := "PEP 814: frozendict is immutable; dictobject.c:3436-3442", status := .refuted
    prop := ``FromKeysFrozenStable, thm := some ``fromKeysFrozenStable_refuted
    bug := some "dictset-fromkeys-frozendict-rewritten"
    notes := "F.fromkeys for a frozendict subclass F calls F(d) with the untracked copy d (:3593); a G.fromkeys whose G() returns d finds it untracked, skips the copy, and fills d in place (:3538-3555)." },
  { id := "dict-fromkeys-no-crash", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_FromKeys", "dict_fromkeys_impl"]
    statement := "For every key type keeping the hash/eq contract, fromkeys never crashes, whatever cls() returns and whatever the iterable."
    source := "invariant: no crash", status := .refuted
    prop := ``FromKeysNoCrash, thm := some ``fromKeysNoCrash_refuted
    bug := some "dictset-fromkeys-gc-track-non-gc"
    notes := "D.fromkeys([]) for a dict subclass whose __new__ returns a bytes object: :3596-3597 run _PyObject_GC_IS_TRACKED and _PyObject_GC_TRACK on an object with no GC header, modelled as a crash." },
  { id := "dict-set-fromkeys-body", pyFile := "Objects/dictobject.c", pyFns := ["dict_set_fromkeys"]
    statement := "For every key protocol: a failed resize to a general table is the result; otherwise each step takes the next entry of the set as _PySet_NextEntryRef finds it after the last insertdict, which a key's __eq__ may have changed, and insertdicts it with its stored hash, a failure being the result in the state it left."
    source := "dictobject.c:3389-3413", status := .proven
    prop := ``DictSetFromkeysBody, thm := some ``dictSetFromkeysBody_proven },
  { id := "dict-iter-yields", pyFile := "Objects/dictobject.c",
    pyFns := ["dict_iter", "dict___reversed___impl", "dictiter_iternextkey_lock_held",
      "dictiter_iternextvalue_lock_held", "dictiter_iternextitem_lock_held", "dictreviter_iter_lock_held"]
    statement := "On a well-formed dict of either form, list(it) by next() hands back the keys for a key iterator, the values for a value iterator and the pairs for an item iterator, forward in the order of the list and reversed backward; iter(d) is the forward key iterator and reversed(d) the backward one."
    source := "Doc/library/stdtypes.rst: iter(d), reversed(d); dictobject.c:5438-5443, :6352-6358", status := .proven
    prop := ``IterYields, thm := some ``iterYields_proven },
  { id := "dict-iter-len", pyFile := "Objects/dictobject.c", pyFns := ["dictiter_len"]
    statement := "__length_hint__ of a dict iterator is what is left while the iterator is alive and the dict has the size it had, and 0 otherwise; a new iterator over a dict of n items says n."
    source := "PEP 424; dictobject.c:5636-5644", status := .proven
    prop := ``DictIterLen, thm := some ``dictIterLen_proven
    notes := "ma_used and len are Py_ssize_t, below 2**63: a type invariant." },
  { id := "dict-table-geometry", pyFile := "Objects/dictobject.c",
    pyFns := ["new_keys_object", "insert_to_emptydict", "insertion_resize", "insert_combined_dict"]
    statement := "For every key protocol: new_keys_object gives 2**l empty slots, no entry, USABLE_FRACTION(2**l) usable, the asked kind, and indices of 1, 2, 4 or 8 bytes as 2**l is below 2**8, below 2**16, at least 2**32, or between, which is its __sizeof__; insert_to_emptydict the 8-slot table, unicode exactly for an exact str key, 4 usable and the one entry; insertion_resize a table of calculate_log2_keysize(GROWTH_RATE(used)) with USABLE_FRACTION of it less used usable, unicode exactly when the dict was and the caller allows it; insert_combined_dict makes a general table for a non-str key into a unicode one, split ones included, of size calculate_log2_keysize(GROWTH_RATE(used)) whatever its size was, with USABLE_FRACTION of that size less used and the new entry usable (so a 5-key str dict given d[1] = 2 then d[2] = 3 stays at 16 slots); otherwise with room it keeps size and kind and appends with one usable fewer, and with no room it takes the insertion_resize size, unicode exactly when the table was, with the same usable count; the entry is always last."
    source := "dictobject.c:794-847, :1861-1909, :2051-2095; visible through sys.getsizeof", status := .proven
    prop := ``TableGeometry, thm := some ``tableGeometry_proven
    notes := "Checked on 3.15.2: __sizeof__ of dict.fromkeys(range(85)) is 2248 = 48+32+2**7+85*24, of range(86) 4672 = 48+32+2**9+170*24; six str keys give the unicode 256, not the general 336; a str dict of 20 keys deleted down to one is 464 and becomes 224 (8 slots, general) on d[1] = 2, not the 632 of a conversion at its 32 slots." },
  { id := "dict-setdefault-split-fallthrough", pyFile := "Objects/dictobject.c",
    pyFns := ["dict_setdefault_ref_lock_held"]
    statement := "For every key protocol, on a split table: a key that is not an exact str goes through _Py_dict_lookup, whose failure is the result, a miss inserts the default by insert_combined_dict with status 0, and a slot with a value gives status 1 and it; an exact str key that insert_split_key can neither find nor add inserts the default the same way on the shared keys it left."
    source := "dictobject.c:4817-4862; checked on 3.15.2: o.__dict__.setdefault(5, 'v') stores the value", status := .proven
    prop := ``SetdefaultSplitFallthrough, thm := some ``setdefaultSplitFallthrough_proven },
  { id := "dict-setdefault-refines", pyFile := "Objects/dictobject.c",
    pyFns := ["dict_setdefault_ref_lock_held"]
    statement := "For an honest key protocol and a well-formed dict: setdefault of a present key gives status 1 and its value, the dict unchanged; of an absent key stores the default, status 0, by insert_to_emptydict on an empty table and insert_combined_dict otherwise, as d[key] = default would; the one failure is MemoryError."
    source := "dict.setdefault docstring", status := .proven
    prop := ``SetdefaultRefines, thm := some ``setdefaultRefines_proven },
  { id := "dict-setdefault-split-str", pyFile := "Objects/dictobject.c",
    pyFns := ["dict_setdefault_ref_lock_held"]
    statement := "For every key protocol and an exact str key on a split table: a failed insert_split_key is the result; a shared-keys slot with a value gives status 1 and that value; one with none stores the default there with _PyDict_InsertSplitValue, status 0."
    source := "dictobject.c:4817-4830", status := .proven
    prop := ``SetdefaultSplitStr, thm := some ``setdefaultSplitStr_proven },
  { id := "dict-setdefault-hash-combined", pyFile := "Objects/dictobject.c",
    pyFns := ["dict_setdefault_ref_lock_held"]
    statement := "For every key protocol, __hash__ and __eq__ that raise or mutate included: a failing hash is the result through dict_unhashable_type (a TypeError reworded to cannot use 'T' as a dict key, others as they are) in the state __hash__ left; on the empty keys the default goes in by insert_to_emptydict, status 0; on a combined table _Py_dict_lookup's failure is the result in the state it left, a miss inserts the default by insert_combined_dict into that state, status 0, and a hit gives status 1 and the value."
    source := "dictobject.c:4794-4815, :4833-4870; checked on 3.15.2: {}.setdefault([], 1) raises TypeError(\"cannot use 'list' as a dict key (unhashable type: 'list')\"), a raising __hash__'s ValueError passes as it is, a raising __eq__ against a colliding key propagates with the dict unchanged, an __eq__ that clears the dict leaves the default as the only item", status := .proven
    prop := ``SetdefaultHashCombined, thm := some ``setdefaultHashCombined_proven },
  { id := "dict-update-uniq-run", pyFile := "Objects/dictobject.c", pyFns := ["PyDict_Update", "_PyDict_MergeUniq"]
    statement := "For an honest key protocol and a well-formed dict b on the fast route: PyDict_Update refuses what is not a dict and a frozendict, and otherwise stores every pair of b over the receiver's in order, the fold of d[k] = v, or MemoryError; _PyDict_MergeUniq on a non-empty dict that holds the key of b's first pair stops with -2 and that key in dupkey, or MemoryError."
    source := "Doc/c-api/dict.rst PyDict_Update; dictobject.c:4379-4396, :4227-4243", status := .proven
    prop := ``UpdateUniqRun, thm := some ``updateUniqRun_proven },
  { id := "dict-frozendict-hash-body", pyFile := "Objects/dictobject.c",
    pyFns := ["frozendict_hash", "frozendict_pair_hash", "_shuffle_bits"]
    statement := "For every value hash, which may raise and may change the frozendict: a stored ma_hash is the answer with nothing run; a failed recursion guard is the result; the loop takes the next item by _PyDict_Next on the table as the last value hash left it, a raising value hash is the result in the state it left with nothing stored, a value hash of -1 reported as success is SystemError, and otherwise the pair hash of the stored key hash and the value hash is shuffled into the accumulator; at the end the result is the finish of the accumulator and ma_used as the loop left it, stored in ma_hash."
    source := "dictobject.c:8362-8449", status := .proven
    prop := ``FrozendictHashBody, thm := some ``frozendictHashBody_proven },
  { id := "dict-frozendict-pair-is-tuple", pyFile := "Objects/dictobject.c",
    pyFns := ["frozendict_pair_hash"]
    statement := "For any element type and element hash: when two elements hash to ha and hb, neither -1, tuple_hash of a fresh 2-tuple of them (the BytesObj.Seq model of Objects/tupleobject.c:371-414) is the frozendict_pair_hash of ha and hb, and is cached in the tuple."
    source := "dictobject.c:8366-8398 ('Code copied from tuple_hash()')", status := .proven
    prop := ``FrozendictPairIsTuple, thm := some ``frozendictPairIsTuple_proven },
  { id := "dict-frozendict-hash-frozenset", pyFile := "Objects/dictobject.c",
    pyFns := ["frozendict_hash", "frozendict_pair_hash", "_shuffle_bits"]
    statement := "hash(frozendict(d)) == hash(frozenset(d.items())): for a well-formed frozendict, combined or split, with no stored hash, and value hashes that answer (never -1) without touching it, frozendict_hash answers frozensetHashOf of the pair hashes of its items and stores it, so every well-formed frozenset whose stored hashes are those pair hashes in any order has the same frozenset_hash."
    source := "dictobject.c:8400-8449 ('Code copied from frozenset_hash()'); setobject.c:979-1027; checked on 3.15.2 for int, str, tuple and None items", status := .proven
    prop := ``FrozendictHashIsFrozensetHash, thm := some ``frozendictHashIsFrozensetHash_proven
    notes := "The fuel is any amount above the size of the table, so it is no assumption about the frozendict." },
  { id := "dict-ctor-body", pyFile := "Objects/dictobject.c",
    pyFns := ["anydict_new_untracked", "frozendict_new_untracked", "dict_vectorcall", "frozendict_vectorcall",
      "frozendict_new", "PyFrozenDict_New"]
    statement := "For every key protocol and argument: dict(...) and frozendict(...) with more than one positional argument raise TypeError('<name> expected at most 1 argument, got N') before allocating; frozendict(x) for an exact frozendict x, no keywords and the exact type is x itself, a subclass or a keyword giving a new object; a failed allocation is the result; the new object is empty (Py_EMPTY_KEYS, ma_used 0, ma_hash -1 for a frozendict); a failed update from the argument is the result and stops the keywords, which are then stored in turn (PyDict_SetItem, _PyAnyDict_SetItem), the first failure being the result; frozendict_new is dict_update_common named 'frozendict' on a new object; PyFrozenDict_New(x) is x for an exact frozendict, else frozendict_new on (x,) after a PyTuple_Pack that may fail, or on () for NULL."
    source := "dictobject.c:5313-5436, :8454-8512; checked on 3.15.2: frozendict(x) is x, a subclass S(x) is not", status := .proven
    prop := ``CtorBody, thm := some ``ctorBody_proven },
  { id := "dict-items-contains-body", pyFile := "Objects/dictobject.c", pyFns := ["dictitems_contains"]
    statement := "For every key protocol and every value comparison, which may raise and may change the dict: an object that is not a 2-tuple is not in d.items(), with nothing run; otherwise a failed PyDict_GetItemRef on its first item is the result in the state it left, a missing key is False, and a present one answers found == value, found on the left, in the state the lookup left."
    source := "dictobject.c:7038-7056", status := .proven
    prop := ``ItemsContainsBody, thm := some ``itemsContainsBody_proven },
  { id := "dict-items-contains-refines", pyFile := "Objects/dictobject.c", pyFns := ["dictitems_contains"]
    statement := "(key, value) in d.items() is 'key in d and d[key] == value': for an honest key protocol and a well-formed dict, with any value comparison, a key the dict does not hold gives False with nothing changed, and one it holds with value w gives what w == value gives on the dict as it was."
    source := "Doc/library/stdtypes.rst dictionary view objects: items views are set-like", status := .proven
    prop := ``ItemsContainsRefines, thm := some ``itemsContainsRefines_proven },
  { id := "dict-view-all-contained-body", pyFile := "Objects/dictobject.c", pyFns := ["all_contained_in"]
    statement := "For every world, whose iterators and containment tests may raise and may change anything: a failed iter(self) is the result; each turn a raising next() is the result, the end is True, and an item is tested by PySequence_Contains(other, item) in the state next() left, whose exception or False is the result and whose True goes on from the state it left."
    source := "dictobject.c:6483-6504", status := .proven
    prop := ``ViewAllContainedBody, thm := some ``viewAllContainedBody_proven },
  { id := "dict-view-richcompare-body", pyFile := "Objects/dictobject.c",
    pyFns := ["dictview_richcompare", "all_contained_in"]
    statement := "For every world: an other that is neither a set nor a keys or items view is NotImplemented with nothing run; otherwise len(self), then len(other), either exception being the result; then, when the operator's length test (== and != equal, < <= > >= as written) fails the answer is False (True for !=); when it holds, all_contained_in(self, other), or (other, self) for > and >=, from the state the sizes left, its exception being the result and its answer the answer, negated for !=."
    source := "dictobject.c:6507-6563; checked on 3.15.2: a set subclass whose __len__ raises makes every operator raise, != included", status := .proven
    prop := ``ViewRichcompareBody, thm := some ``viewRichcompareBody_proven },
  { id := "dict-view-compare-refines", pyFile := "Objects/dictobject.c",
    pyFns := ["dictview_richcompare", "all_contained_in"]
    statement := "Views compare as sets: for a keys or items view and a set or view that behave as finite sets xs and ys under an equivalence (len, iter and in agree and change nothing, no two elements equal), ==, !=, <, <=, >, >= answer xs = ys, xs != ys, proper subset, subset, proper superset, superset, although the body tests one direction and the lengths (pigeonhole)."
    source := "Doc/library/stdtypes.rst dictionary view objects: keys views are set-like; checked on 3.15.2 for 20000 random int dicts and sets, keys and items views, and frozensets", status := .proven
    prop := ``ViewCompareRefines, thm := some ``viewCompareRefines_proven },
  { id := "dict-view-isdisjoint-body", pyFile := "Objects/dictobject.c", pyFns := ["dictviews_isdisjoint"]
    statement := "For every world: self is other answers len(view) == 0 with nothing run; for a set or keys or items view other, the view's length is read before len(other) runs, len(other)'s exception is the result, and the two swap when other is longer; then iter() of the one iterated, whose failure is the result, and each turn a raising next() is the result, the end is True, and an item tested by PySequence_Contains against the other operand gives its exception, False on a hit, or goes on from the state it left."
    source := "dictobject.c:6904-6952; checked on 3.15.2: a set subclass whose __len__ grows the dict is still swapped by the old length (its __contains__ is called, not its __iter__)", status := .proven
    prop := ``ViewIsdisjointBody, thm := some ``viewIsdisjointBody_proven },
  { id := "dict-view-disjoint-refines", pyFile := "Objects/dictobject.c", pyFns := ["dictviews_isdisjoint"]
    statement := "isdisjoint is 'no element in common': for a keys or items view and a distinct operand that behave as finite sets xs and ys under an equivalence, view.isdisjoint(other) is True exactly when no element of ys equals one of xs, whichever of the two the body iterates."
    source := "isdisjoint docstring (dictobject.c:6954-6955); checked on 3.15.2 for 20000 random cases, sets and lists", status := .proven
    prop := ``ViewDisjointRefines, thm := some ``viewDisjointRefines_proven },
  { id := "dict-view-intersect-body", pyFile := "Objects/dictobject.c", pyFns := ["_PyDictView_Intersect"]
    statement := "For every world: the operands swap when self is not a keys or items view; with n the view's length on entry, an exact set other with n <= len(other) is other.intersection(self); otherwise a keys or items view other longer than n swaps with self, then PySet_New(NULL) and iter() of the one iterated, each failure the result, and the loop: a raising next() is the result, the end gives the new set, an item is tested against the view (its exception the result), a miss goes on, a hit is PySet_Add(result, item), whose failure is the result."
    source := "dictobject.c:6661-6743", status := .proven
    prop := ``ViewIntersectBody, thm := some ``viewIntersectBody_proven
    notes := "No refinement to set semantics: the loop's PySet_Add effect would need a result-set model in the abstract world; the difftest runs it in envWorld." },
  { id := "dict-view-setops-body", pyFile := "Objects/dictobject.c",
    pyFns := ["dictviews_to_set", "dictviews_sub", "dictviews_or", "dictviews_xor"]
    statement := "For every world: dictviews_to_set is PySet_New of the dict for a keys view of an exact dict or frozendict and of the object itself otherwise; -, | and a ^ not between two items views are that set (its failure the result) then difference_update(other), _PySet_Update or symmetric_difference_update(other) from the state it left (its failure the result), and otherwise the set; ^ between two items views is dictitems_xor of their dicts."
    source := "dictobject.c:6625-6655, :6746-6758, :6863-6882", status := .proven
    prop := ``ViewSetOpsBody, thm := some ``viewSetOpsBody_proven },
  { id := "dict-view-setops-model", pyFile := "Objects/dictobject.c",
    pyFns := ["dictviews_to_set", "dictviews_sub", "dictviews_or", "dictviews_xor"]
    statement := "Run with the dict and set models as callees, d.keys() - o, d.keys() | o and (unless both are items views) d.keys() ^ o are makeNewSet from the dict (exact keys view) or from iterating the view, then setDifferenceUpdateMulti, setUpdate or setSymmetricDifferenceUpdate with o, each failure the result."
    source := "dictobject.c:6625-6655, :6746-6758, :6863-6882", status := .proven
    prop := ``ViewSetOpsModel, thm := some ``viewSetOpsModel_proven },
  { id := "dict-items-xor-body", pyFile := "Objects/dictobject.c",
    pyFns := ["dictitems_xor_lock_held", "dictitems_xor"]
    statement := "For every world: copy d1 to temp, then PySet_New(NULL), each failure the result; the loop reads d2 by _PyDict_Next as each turn finds it (no size check): the key is looked up in temp with d2's stored hash (exception the result), a hit compares temp's value with d2's, temp's on the left (exception the result); an equal pair is deleted from temp, an unequal pair or a miss is added to the result as a new tuple, each failure the result; then temp.items() and _PySet_Update(result, remaining), each failure the result."
    source := "dictobject.c:6761-6860; checked on 3.15.2: d2 cleared and refilled by a value's __eq__ mid-walk gives no RuntimeError", status := .proven
    prop := ``ItemsXorBody, thm := some ``itemsXorBody_proven },
  { id := "dict-view-repr-body", pyFile := "Objects/dictobject.c", pyFns := ["dictview_repr"]
    statement := "For every world: a failed Py_ReprEnter is the result and a view already being printed is '...', neither leaving; otherwise a failed list(view) or a failed repr of the list is the result, and success is '<type name>(<repr of the list>)', with Py_ReprLeave the last thing done on each of these paths, on the state the last call left."
    source := "dictobject.c:6566-6587; checked on 3.15.2: d[1] = d.values() prints dict_values([dict_values([...])]), and a view whose element's repr raised prints normally afterwards", status := .proven
    prop := ``ViewReprBody, thm := some ``viewReprBody_proven
    notes := "The allocation failure of the '...' string and of the formatted result is not modelled." },
  { id := "dict-watch-unwatch", pyFile := "Objects/dictobject.c",
    pyFns := ["PyDict_Watch", "PyDict_Unwatch", "validate_watcher_id"]
    statement := "For every watcher table, id and tag: PyDict_Watch and PyDict_Unwatch refuse a non-dict with 'Cannot watch non-dictionary' whatever the id; then an id outside 0..7 is 'Invalid dict watcher ID <id>' and an empty slot 'No dict watcher set for ID <id>'; otherwise watch sets bit id of _ma_watcher_tag and no other bit, and unwatch clears bit id and keeps the other 63."
    source := "Doc/c-api/dict.rst PyDict_Watch, PyDict_Unwatch; dictobject.c:8150-8199; checked on 3.15.2 through _testcapi (ids -2**31, -1, 8, 2**31-1, list and frozendict targets)", status := .proven
    prop := ``WatchUnwatchSpec, thm := some ``watchUnwatchSpec_proven
    notes := "GIL build: the FT_ATOMIC_OR/AND of the free-threaded build are plain stores." },
  { id := "dict-add-clear-watcher", pyFile := "Objects/dictobject.c",
    pyFns := ["PyDict_AddWatcher", "PyDict_ClearWatcher", "validate_watcher_id"]
    statement := "For every watcher table and callback: PyDict_AddWatcher stores the callback in the lowest empty slot from 3 on and returns its id, no other slot changed, and with slots 3 to 7 taken raises 'no more dict watcher IDs available' with the table unchanged; PyDict_ClearWatcher of an id validate_watcher_id refuses is that error with the table unchanged, otherwise empties that slot only; clearing the id just added gives back the original table."
    source := "Doc/c-api/dict.rst PyDict_AddWatcher, PyDict_ClearWatcher; dictobject.c:8201-8238; checked on 3.15.2: slots 0 and 2 are taken at startup, the first ids are 3, 4, 5", status := .proven
    prop := ``AddClearWatcherSpec, thm := some ``addClearWatcherSpec_proven
    notes := "GIL build: watcher_mutex is a no-op there." },
  { id := "dict-send-event", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_SendEvent", "dict_event_name"]
    statement := "For every world, watcher table, callbacks (which may fail and may change the world, the table included) and unraisable hook: _PyDict_SendEvent walks slots 0 to 7 in order and slot i runs its callback exactly when bit i of watcher_bits is set and the table, as the world stands then, holds one; a failing callback goes to the unraisable hook as 'Exception ignored in PyDict_EVENT_<EVENT> watcher callback for <dict at %p>' and the walk goes on. The six event names are distinct, each PyDict_EVENT_ and the event."
    source := "Doc/c-api/dict.rst PyDict_WatchCallback; dictobject.c:8240-8279; checked on 3.15.2 through _testcapi with logging, raising and 'second' callbacks", status := .proven
    prop := ``SendEventSpec, thm := some ``sendEventSpec_proven },
  { id := "dict-sizeof", pyFile := "Objects/dictobject.c",
    pyFns := ["dict___sizeof___impl", "_PyDict_SizeOf", "_PyDict_SizeOf_LockHeld", "_PyDict_KeysSize"]
    statement := "For every type size, keys reference count and dict: d.__sizeof__() of a combined dict owning its keys is the type size plus 32 + 2**log2_index_bytes + USABLE_FRACTION(2**log2_size) entries of 24 (general) or 16 bytes; with Py_EMPTY_KEYS it is the type size; a split dict adds 8 bytes per slot the shared keys can hold, and the keys object only when it is their sole owner; after d.clear() it is the type size, unless the values are embedded in the object, which keeps the size."
    source := "dict.__sizeof__ docstring; comment at dictobject.c:5096-5097; checked on 3.15.2: {} 48, {1: 1} 208, cleared 48, frozendict() 56, an orphaned instance dict 280 then 1048 once its class is collected; the difftest compares __sizeof__ after every step", status := .proven
    prop := ``SizeofSpec, thm := some ``sizeofSpec_proven
    notes := "tp_basicsize and dk_refcnt are inputs: the model has no type objects and no reference counts." },
  { id := "dict-unhashable-type", pyFile := "Objects/dictobject.c", pyFns := ["dict_unhashable_type"]
    statement := "For every key protocol, dict or frozendict, key and exception: an exception of exactly TypeError becomes TypeError(\"cannot use '<type>' as a dict key (<str of it>)\"), 'frozendict key' for a frozendict; any other exception, a TypeError subclass included, passes unchanged; a failed hash at the opening of an entry point fails that way in the state __hash__ left."
    source := "dictobject.c:2441-2460; checked on 3.15.2: {}[[]], frozendict()[[]], a __hash__ raising TypeError('a', 'b'), a TypeError subclass, ValueError", status := .proven
    prop := ``UnhashableSpec, thm := some ``unhashableSpec_proven },
  { id := "dict-contains-impl", pyFile := "Objects/dictobject.c", pyFns := ["dict___contains___impl"]
    statement := "For every key protocol: d.__contains__(key) with a failing hash is dict_unhashable_type's error in the state __hash__ left, with a raising lookup that error in the state it left; for an honest key on a well-formed dict, combined or split, it is whether the list holds the key, the dict unchanged."
    source := "dict.__contains__ docstring; dictobject.c:4725-4737, :5234-5244; the difftest runs d.__contains__(k)", status := .proven
    prop := ``ContainsImplSpec, thm := some ``containsImplSpec_proven },
  { id := "dict-clear-wrappers", pyFile := "Objects/dictobject.c",
    pyFns := ["dict_clear_impl", "PyDict_Clear", "_PyDict_Clear_LockHeld"]
    statement := "For every well-formed dict, combined or split (embedded values or not): dict.clear() returns None and leaves a well-formed dict with an empty list, as do PyDict_Clear and _PyDict_Clear_LockHeld; on anything PyDict_Check refuses, a frozendict included, those two change nothing."
    source := "dict.clear docstring; Doc/c-api/dict.rst PyDict_Clear; dictobject.c:3126-3137, :4924-4929; checked on 3.15.2 with _testlimitedcapi.dict_clear on a frozendict", status := .proven
    prop := ``ClearWrappersSpec, thm := some ``clearWrappersSpec_proven },
  { id := "dict-keys-values-items-lists", pyFile := "Objects/dictobject.c",
    pyFns := ["keys_lock_held", "values_lock_held", "items_lock_held", "PyDict_Keys", "PyDict_Values", "PyDict_Items"]
    statement := "For each of keys_lock_held, values_lock_held, items_lock_held, PyDict_Keys, PyDict_Values and PyDict_Items, with every allocation (PyList_New, and for items each PyTuple_New(2)), which may fail and may run finalizers that change the dict: a non-dict is SystemError with nothing done; a failed allocation of a turn is the result in the state it left (for items, the list first, then the tuples one by one, the first failure ending it); the loop starts over if ma_used moved, else fills the list by a walk of the dict as the allocation left it; while finalizers keep the dict well formed (combined or split) the fill never has the wrong length and the list is the dict's keys, values or pairs in order; with allocations that run nothing it is the given dict's, unchanged."
    source := "Doc/c-api/dict.rst PyDict_Keys, PyDict_Values, PyDict_Items; dictobject.c:3811-3970, the comment at :3830-3833; checked on 3.15.2 through _testlimitedcapi.dict_keys/dict_values/dict_items (list, int and str raise SystemError); the difftest calls them on dicts, frozendicts and lists", status := .proven
    prop := ``ListsSpec, thm := some ``listsSpec_proven
    notes := "The retry loop has no bound in C; the model's fuel is not a Python outcome." },
  { id := "dict-init-is-update", pyFile := "Objects/dictobject.c", pyFns := ["dict_init"]
    statement := "For every key protocol (which may raise or change the dict), argument, keyword dict and dict: dict.__init__(d, *args, **kwds) with at most one positional argument does exactly what d.update(*args, **kwds) does, results, exceptions and resulting dict alike, so it adds to a non-empty dict; with more, each raises TypeError naming itself ('dict expected at most 1 argument, got N', 'update ...') and changes nothing."
    source := "dict docs; dictobject.c:4007-4039, :5356-5360; checked on 3.15.2: d = {1: 2}; d.__init__({3: 4}, x=5) gives {1: 2, 3: 4, 'x': 5}; the difftest runs d.__init__ beside d.update", status := .proven
    prop := ``InitIsUpdate, thm := some ``initIsUpdate_proven },
  { id := "dict-frozendict-getnewargs", pyFile := "Objects/dictobject.c", pyFns := ["frozendict_getnewargs"]
    statement := "For an honest key protocol and a well-formed frozendict fd, exact or a subclass instance: a failed allocation of the new dict is the result; for an exact frozendict or a subclass keeping __iter__ (keys() and __getitem__ never called) the result is MemoryError, only when a table of at most len(fd) items is too big for dictresize (or the merge's presize asks for 2**64 slots), or else the 1-tuple of a new plain dict holding exactly fd's pairs in fd's order, the tuple's allocation failure being the result; for a subclass a failing lookup of keys is the result; for a subclass overriding __iter__ a raising keys() is the result, and keys() answering ks with self[k] answering vs gives MemoryError only when a table of at most len(ks) items is too big, and otherwise the 1-tuple of a new dict holding those pairs stored in that order."
    source := "pickle protocol (object.__getnewargs__); comment at dictobject.c:8305; checked on 3.15.2: frozendict({2: 3, 1: 4}).__getnewargs__() is ({2: 3, 1: 4},), as is F({2: 3, 1: 4}).__getnewargs__() for class F(frozendict), and pickle (protocols 2-5), copy.copy and copy.deepcopy give back an F with its items; a subclass overriding keys()/__getitem__ only still gets its table, one overriding __iter__ too gets keys()/self[k], a raising keys() or __getattribute__('keys') propagates; the difftest runs it on frozendicts and on both kinds of subclass", status := .proven
    prop := ``GetnewargsSpec, thm := some ``getnewargsSpec_proven },
  { id := "dict-next", pyFile := "Objects/dictobject.c", pyFns := ["PyDict_Next", "_PyDict_Next"]
    statement := "For every dict and position: PyDict_Next and _PyDict_Next answer 0 at once on what is not a dict or frozendict, and on a negative position; a call that answers moves the position forward; on a well-formed dict, combined or split, the documented loop from 0 visits its pairs in order, ma_used of them, then answers 0; _PyDict_Next's *phash is, at every position of a well-formed dict, the hash of the key it reports, and its loop gives each pair with the hash of its key."
    source := "Doc/c-api/dict.rst PyDict_Next; dictobject.c:3144-3230; checked on 3.15.2: set(d) uses the hash _PyDict_Next reports (a key whose __hash__ changed after insertion is found in set(d) only under its old hash); the difftest calls _testlimitedcapi.dict_next with positions -2**63 to 2**63-1", status := .proven
    prop := ``NextSpec, thm := some ``nextSpec_proven },
  { id := "dict-iter-reduce", pyFile := "Objects/dictobject.c", pyFns := ["dictiter_reduce"]
    statement := "For every dict, every state of each of the six dict iterators and every outcome of the builtins lookup and tuple allocation: it.__reduce__() gives what list(it) would give then, without advancing it; a failing list is the result even if builtins.iter is gone, then a failed lookup of builtins.iter, then a failed allocation; a dict that changed size gives RuntimeError('dictionary changed size during iteration'), an exhausted iterator []; on a well-formed dict, combined or split, a new forward iterator gives the list in order and a reverse one the list reversed."
    source := "pickle protocol (__reduce__); dictobject.c:6360-6373; checked on 3.15.2: iter({1: 2, 3: 4, 5: 6}).__reduce__() is (iter, ([1, 3, 5],)), after one next (iter, ([3, 5],)) with list(it) still [3, 5], exhausted (iter, ([],)), after d[7] = 8 RuntimeError, with builtins.iter deleted AttributeError unless the size changed; the difftest runs it_reduce on all six iterators", status := .proven
    prop := ``ReduceSpec, thm := some ``reduceSpec_proven },
  { id := "dict-has-only-string-keys", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_HasOnlyStringKeys"]
    statement := "For every key type in which an exact str passes PyUnicode_Check and every well-formed dict, combined or split: _PyDict_HasOnlyStringKeys answers whether every key is a str or an instance of a str subclass; the shortcut for a unicode or split table agrees with the walk, and a general table that has lost its non-str keys answers 1."
    source := "Doc/c-api/arg.rst PyArg_ValidateKeywordArguments; dictobject.c:1797-1810; checked on 3.15.2: types.SimpleNamespace({1: 2}) and SimpleNamespace({'a': 1, 2: 3}) raise TypeError: keywords must be strings, SimpleNamespace accepts a str-subclass key, a dict that held 1 and lost it, and an instance __dict__", status := .proven
    prop := ``HasOnlyStringKeysSpec, thm := some ``hasOnlyStringKeysSpec_proven },
  { id := "dict-delitemif-body", pyFile := "Objects/dictobject.c", pyFns := ["delitemif_lock_held", "_PyDict_DelItemIf"]
    statement := "For every key protocol (a __hash__ and __eq__ that raise or change the dict included) and every predicate: a failing hash is the result exactly as raised, not reworded by dict_unhashable_type; a failing lookup is the result in the state it left; no slot or no value answers 0, no KeyError; with a value the predicate runs on the state the lookup left, its failure being the result, false answering 0, and true handing the slot to delitem_common on the state it left, answering 1."
    source := "dictobject.c:2981-3034; checked on 3.15.2: _weakref._remove_dead_weakref({}, []) raises TypeError(\"unhashable type: 'list'\"), a raising __eq__ propagates, a missing key is silent; the difftest runs _remove_dead_weakref on dicts holding dead, live and non-weakref values with raising, mutating and unhashable keys", status := .proven
    prop := ``DelItemIfBody, thm := some ``delItemIfBody_proven },
  { id := "dict-delitemif-refines", pyFile := "Objects/dictobject.c", pyFns := ["delitemif_lock_held", "_PyDict_DelItemIf"]
    statement := "For an honest key protocol, a well-formed dict and a predicate that only answers (as is_dead_weakref): an absent key answers 0 and leaves the dict; a present key whose value fails the predicate answers 0 and leaves it; one whose value passes is deleted as del d[key] would, answering 1."
    source := "_weakref._remove_dead_weakref docstring ('Atomically remove key from dict if it points to a dead weakref'); checked on 3.15.2: with d = {1: dead, 2: live, 3: 7} the call on 1 removes it, on 2 and 9 changes nothing, on 3 raises TypeError('not a weakref') with d unchanged", status := .proven
    prop := ``DelItemIfRefines, thm := some ``delItemIfRefines_proven },
  { id := "dict-string-api", pyFile := "Objects/dictobject.c",
    pyFns := ["PyDict_GetItemStringRef", "PyDict_SetItemString", "PyDict_DelItemString", "PyDict_ContainsString"]
    statement := "For every key protocol, receiver, value and outcome of PyUnicode_FromString: a failed decoding is the result with the receiver untouched, a list included; a decoded key goes to PyDict_GetItemRef, PyDict_SetItem on the interned key, PyDict_DelItem or PyDict_Contains, the readers refusing a non-dict with SystemError; for an honest protocol and a well-formed dict that is not frozen, GetItemStringRef answers the value held for the key, ContainsString whether it is held, SetItemString stores under the interned key as d[key] = value would or raises MemoryError when the table cannot grow, DelItemString deletes as del d[key] would or raises KeyError(key) changing nothing."
    source := "Doc/c-api/dict.rst (same as the object-API function, key as UTF-8 const char*); dictobject.c:5258-5268, :5523-5562; checked on 3.15.2 through _testlimitedcapi.dict_setitemstring/dict_delitemstring and _testcapi.dict_getitemstringref/dict_containsstring: b'\\xff' raises UnicodeDecodeError on a dict and a list alike, ([], b'a') SystemError, a frozendict refuses the writers and answers the readers, the stored key is the interned str while an equal key already present stays, deleting a missing key raises KeyError; the difftest runs all four", status := .proven
    prop := ``StringApiSpec, thm := some ``stringApiSpec_proven },
  { id := "dict-known-hash-body", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_GetItem_KnownHash", "_PyDict_SetItem_KnownHash", "_PyDict_SetItem_KnownHash_LockHeld"]
    statement := "For every key protocol and every hash the caller passes, the key's or not: _PyDict_GetItem_KnownHash refuses what is not a dict or frozendict with SystemError, and otherwise never calls __hash__, a failing lookup being the result in the state it left and otherwise the value found (NULL for none) in that state; _PyDict_SetItem_KnownHash refuses a non-dict with SystemError and a frozendict with TypeError, and otherwise, without calling __hash__, stores by insert_to_emptydict on the empty keys and insertdict otherwise under the hash given."
    source := "dictobject.c:2489-2509, :2828-2862; checked on 3.15.2 through _testinternalcapi.dict_getitem_knownhash: the key 1 with hash 5 misses in {1: 2}, a frozendict answers, a list raises SystemError; the difftest calls it with the key's hash and others, and OrderedDict.__setitem__ runs _PyDict_SetItem_KnownHash_LockHeld", status := .proven
    prop := ``KnownHashBody, thm := some ``knownHashBody_proven },
  { id := "dict-known-hash-refines", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_GetItem_KnownHash", "_PyDict_SetItem_KnownHash", "_PyDict_SetItem_KnownHash_LockHeld"]
    statement := "For an honest key protocol and a well-formed dict, with the key's own hash: _PyDict_GetItem_KnownHash answers the value the dict holds for the key, the dict unchanged; _PyDict_SetItem_KnownHash on a dict that is not frozen stores the pair as d[key] = value would, or raises MemoryError when the table is too big to grow."
    source := "dictobject.c:2489-2509, :2828-2862 (the comments: 'This returns NULL *with* an exception set if an exception occurred'); checked on 3.15.2: dict_getitem_knownhash({1: 2, 'a': 3}, 'a', hash('a')) is 3", status := .proven
    prop := ``KnownHashRefines, thm := some ``knownHashRefines_proven },
  { id := "dict-getitemstring", pyFile := "Objects/dictobject.c", pyFns := ["PyDict_GetItemString"]
    statement := "For every key protocol, receiver and outcome of decoding the C string: a failed decoding is reported to sys.unraisablehook and the answer is NULL with the receiver untouched, even for a non-dict; otherwise it is dict_getitem on the decoded key: a non-dict NULL silently, a failed hash or a lookup error other than KeyError reported, and for an honest protocol on a well-formed dict, combined or split, the dict's value for the key, unchanged, nothing reported."
    source := "Doc/c-api/dict.rst PyDict_GetItemString; dictobject.c:5505-5520; checked on 3.15.2 through _testlimitedcapi.dict_getitemstring: b'\\xff' reports UnicodeDecodeError ('Exception ignored in PyDict_GetItemString(); consider using PyDict_GetItemStringRef()') for a dict and for [], ([], b'a') is silent, a key __eq__ raising ValueError is reported and one raising KeyError is not; the difftest runs c_gets", status := .proven
    prop := ``GetItemStringSpec, thm := some ``getItemStringSpec_proven },
  { id := "dict-lookup-index-body", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_LookupIndexAndValue", "_PyDict_LookupIndex", "_Py_dict_lookup_threadsafe", "_Py_dict_lookup_threadsafe_stackref", "_PyDict_GetMethodStackRef"]
    statement := "For every key protocol, __hash__ and __eq__ that raise or change the dict included: _PyDict_LookupIndexAndValue and _PyDict_LookupIndex give a failing hash reworded by dict_unhashable_type in the state __hash__ left, and otherwise the lookup under that hash from that state, its failure included, with the index (and value) it found; the default-build threadsafe lookups are _Py_dict_lookup; _PyDict_GetMethodStackRef answers -1 with *method cleared and the lookup's exception for a failing lookup, 1 and the value for a slot with a value, and 0 with *method as it was otherwise."
    source := "dictobject.c:1726-1795, :2463-2483; checked on 3.15.2: a LOAD_ATTR specialization on an instance dict holding a key with the name's hash runs that key's __eq__ once more than the generic path (43 calls for 40 loads)", status := .proven
    prop := ``LookupIndexBody, thm := some ``lookupIndexBody_proven },
  { id := "dict-lookup-index-no-fail", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_LookupIndexAndValue", "_PyDict_LookupIndex"]
    statement := "_PyDict_LookupIndex on an exact str key never fails, as specialize_dict_access_hint (Python/specialize.c:680) assumes for an instance dict that is not split."
    source := "the specializer's assumption; the other callers (specialize.c:420, :1366, :1409) first require a unicode table", status := .refuted
    prop := ``LookupIndexNoFail, thm := some ``lookupIndexNoFail_refuted
    bug := some "dictset-specializer-lookupindex-error-leaks"
    notes := "The counterexample is the reproducer's dict: d[E()] = 0 on an empty dict, E's hash equal to the name's and its __eq__ raising; the general-table lookup of the name runs E.__eq__." },
  { id := "dict-load-global-body", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_LoadGlobalStackRef", "_PyDict_LoadBuiltinsFromGlobals", "_Py_dict_lookup_threadsafe_stackref"]
    statement := "For every key protocol on each dict: _PyDict_LoadGlobalStackRef gives a failing hash with neither dict touched, a failing globals lookup with builtins untouched, a globals value without probing builtins, and otherwise the builtins lookup's failure, value, or NULL with no exception (NameError); _PyDict_LoadBuiltinsFromGlobals refuses a non-dict with SystemError, gives a failing lookup of __builtins__, the current builtins on a miss, a module's dict for a module and any other value itself."
    source := "dictobject.c:2668-2726, Python/ceval.c:3597-3609; checked on 3.15.2: types.FunctionType(code, g).__builtins__ is m.__dict__ for g['__builtins__'] = m a module, the object itself for {} and 5, builtins.__dict__ without the key; with a key whose hash is hash('s0') and whose __eq__ raises ValueError, LOAD_GLOBAL s0 raises it; the difftest runs lglob", status := .proven
    prop := ``LoadGlobalBody, thm := some ``loadGlobalBody_proven
    notes := "Scope: each lookup's __eq__ acts on the dict it probes; a builtins key whose __eq__ changes globals is not modelled." },
  { id := "dict-store-subscript", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_StoreSubscript"]
    statement := "For an honest key protocol and a well-formed dict: d[key] = v stores as assocSet or raises MemoryError changing nothing when the table cannot grow; del d[key] deletes as assocDel or raises KeyError(key) changing nothing when the key is absent."
    source := "language reference: subscription assignment and deletion on a mapping; dictobject.c:3797-3803", status := .proven
    prop := ``StoreSubscriptRefines, thm := some ``storeSubscriptRefines_proven },
  { id := "dict-getitem-api", pyFile := "Objects/dictobject.c", pyFns := ["PyDict_GetItem"]
    statement := "For every key protocol: PyDict_GetItem on a non-dict is NULL with nothing reported; a failing __hash__ is NULL with its exception (not reworded) reported to sys.unraisablehook under the message 'Exception ignored in PyDict_GetItem(); consider using PyDict_GetItemRef() or PyDict_GetItemWithError()'; a failing lookup is NULL, reported under that message unless it matches KeyError; a good lookup gives its value, nothing reported. For an honest protocol and a well-formed dict, combined or split, it is the value held for the key, the dict unchanged."
    source := "Doc/c-api/dict.rst PyDict_GetItem; dictobject.c:2389-2440; checked on 3.15.2 through _testlimitedcapi.dict_getitem (err_msg and exc_value of the hook)", status := .proven
    prop := ``PyDictGetItemSpec, thm := some ``pyDictGetItemSpec_proven },
  { id := "dict-size-api", pyFile := "Objects/dictobject.c", pyFns := ["PyDict_Size"]
    statement := "PyDict_Size of NULL or of something that is neither a dict nor a frozendict raises SystemError (bad internal call); of a well-formed dict or frozendict, combined or split, it is the number of items the dict holds."
    source := "Doc/c-api/dict.rst PyDict_Size ('equivalent to len(p) on a dictionary'); dictobject.c:4608-4615", status := .proven
    prop := ``PyDictSizeSpec, thm := some ``pyDictSizeSpec_proven },
  { id := "dict-getitem-witherror-internal", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_GetItemWithError", "_PyDict_GetItemStringWithError"]
    statement := "For every key protocol: _PyDict_GetItemWithError hashes first and returns a failing hash as raised (no dict_unhashable_type), even for a non-dict receiver; then a non-dict is SystemError; then a failing lookup is the result, else its value, in the state it left. _PyDict_GetItemStringWithError fails with the decoding's exception before looking at the receiver, a non-dict is SystemError, and on a dict, for every key protocol, a failing hash is reworded by dict_unhashable_type, a failing lookup (a stored key's raising __eq__) is that exception in the state it left, never NULL without one, and otherwise the value found. For an honest protocol and a well-formed dict, combined or split, both give the value held for the key (NULL for none), the dict unchanged."
    source := "dictobject.c:2644-2665, :2489-2509, :2615-2641; checked on 3.15.2 through ctypes.pythonapi._PyDict_GetItemStringWithError", status := .proven
    prop := ``GetItemWithErrorInternalSpec, thm := some ``getItemWithErrorInternalSpec_proven },
  { id := "dict-setdel-wrappers", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_SetItem_Take2", "_PyDict_SetItem_Take2_KnownHash", "_PyDict_DelItem_KnownHash", "_PyAnyDict_SetItem"]
    statement := "For every key protocol: _PyDict_SetItem_Take2 and _PyAnyDict_SetItem give a failing __hash__'s exception (reworded by dict_unhashable_type, as a frozendict key on a frozendict) in the state the hash left; Take2 inserts by insert_to_emptydict on the empty keys and by insertdict otherwise; Take2_KnownHash never calls __hash__ and does the same under the hash given; _PyAnyDict_SetItem does what Take2 does on every branch: after the hash, on a combined table or with a key that is not an exact str, a failing lookup (a raising __eq__) is that exception in the state the lookup left, and a good one goes to the tail of insertdict in that state; _PyDict_DelItem_KnownHash refuses a non-dict (SystemError) and a frozendict (TypeError), never calls __hash__, gives the lookup's failure, KeyError(key) on a miss, and on a hit runs delitem_common at the index found on the dict as the lookup left it. For an honest protocol and a well-formed dict, frozen or not, with the key's hash: the setters store as assocSet or raise MemoryError changing nothing, and the deleter deletes as assocDel or raises KeyError(key) changing nothing."
    source := "dictobject.c:2734-2780, :2809-2816, :2938-2979; checked on 3.15.2 through ctypes.pythonapi: a wrong known hash stores a second equal key; _PyDict_DelItem_KnownHash on a frozendict raises 'frozendict object does not support item deletion'", status := .proven
    prop := ``SetDelWrappersSpec, thm := some ``setDelWrappersSpec_proven },
  { id := "dict-replace-item-if-body", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_ReplaceItemIf"]
    statement := "For every key protocol and identity test: _PyDict_ReplaceItemIf gives a failing hash as raised, a failing lookup in the state it left, 0 with nothing stored when the slot holds no value or a value that is not the object expected, and otherwise replaces the value at the index the lookup found, in the state the lookup left, with no second lookup, answering 1 (writing nothing when the replacement is the same object)."
    source := "dictobject.c:3037-3061, :1967-1992", status := .proven
    prop := ``ReplaceItemIfBody, thm := some ``replaceItemIfBody_proven },
  { id := "dict-replace-item-if-refines", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_ReplaceItemIf"]
    statement := "For an honest key protocol and a well-formed dict: _PyDict_ReplaceItemIf on a key the dict does not hold, or whose value is not the very object expected, answers 0 and changes nothing; on a key whose value is expected it answers 1 and the dict maps the key to the replacement (assocSet, still well formed), or is unchanged when the replacement is that same object."
    source := "comment at dictobject.c:3055-3056 ('Do not look up the key again'); lazy-import reification, Objects/lazyimportobject.c:660, :682", status := .proven
    prop := ``ReplaceItemIfRefines, thm := some ``replaceItemIfRefines_proven },
  { id := "dict-new-body", pyFile := "Objects/dictobject.c",
    pyFns := ["new_dict_impl", "new_dict", "new_dict_untracked", "new_frozendict_untracked", "PyDict_New",
      "dict_new_presized"]
    statement := "For every allocation outcome: new_dict, new_dict_untracked and new_frozendict_untracked fail exactly with the allocation's exception, and otherwise hold the keys, values and ma_used given, a dict not frozen, a frozendict frozen with ma_hash -1; PyDict_New() fails with the allocation and otherwise gives a well-formed empty dict, not frozen, on Py_EMPTY_KEYS; dict_new_presized(n, unicode) is PyDict_New() for n <= 5, and above that fails with the keys or object allocation, or gives a well-formed empty dict whose table has 2**17 slots when n > 87381 and otherwise the smallest table of at least 8 slots with room for n items, unicode exactly when asked."
    source := "dictobject.c:906-969, :1053-1057, :2307-2339, :5336-5354; checked on 3.15.2: sys.getsizeof(ctypes.pythonapi._PyDict_NewPresized(n)) is 64 for n <= 5, 352 for 6..10, 632 for 11..21, and 2621528 for every n >= 87381", status := .proven
    prop := ``NewDictBody, thm := some ``newDictBody_proven },
  { id := "dict-new-typed", pyFile := "Objects/dictobject.c", pyFns := ["dict_new", "dict_new_untracked"]
    statement := "For every type and allocation outcome: dict_new_untracked(type) and dict_new(type, args, kwds) fail exactly when _PyType_AllocNoTrack(type, 0) does, with its exception; otherwise the result is an instance of type itself (a subclass gives an instance of the subclass, not an exact dict) that is a well-formed empty dict, not frozen, on Py_EMPTY_KEYS; args and kwds do not change the result; on dict itself it is the allocation dict_vectorcall makes."
    source := "dictobject.c:5313-5354, Objects/typeobject.c:2552-2592; checked on 3.15.2: type(dict.__new__(Sub, [(1, 2)], a=3)) is Sub and the object is {}", status := .proven
    prop := ``DictNewTypedSpec, thm := some ``dictNewTypedSpec_proven },
  { id := "dict-new-presized-api", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_NewPresized"]
    statement := "For every allocation outcome: _PyDict_NewPresized(n) is PyDict_New() for n <= 5; above that it fails with the keys allocation, then the object's, and otherwise is the empty dict, well formed, on a new DICT_KEYS_GENERAL keys object (never a unicode table) of 2**17 slots when n > 87381 and otherwise estimate_log2_keysize(n), with room for n items when n <= 87381."
    source := "dictobject.c:2307-2339; checked on 3.15.2: sys.getsizeof(ctypes.pythonapi._PyDict_NewPresized(6)) is 352, a 16-slot general table; the difftest compares __sizeof__ of the result", status := .proven
    prop := ``NewPresizedSpec, thm := some ``newPresizedSpec_proven },
  { id := "dict-from-items", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_FromItems", "setitem_lock_held"]
    statement := "For every key protocol: a dict display {k0: v0, ...} (BUILD_MAP through _PyDict_FromItems) fails with the allocation before any key is hashed; otherwise it stores the pairs in order by setitem_lock_held into a dict presized for their number (unicode when every key is an exact str), the first failing store being the result. For an honest protocol it is the empty dict updated by each pair in turn (foldl assocSet []), well formed, or MemoryError."
    source := "language reference: dictionary displays ('If a comma-separated sequence of dict items is given, they are evaluated from left to right ... the last one given ... prevails'); dictobject.c:2342-2377, :2819-2825", status := .proven
    prop := ``FromItemsSpec, thm := some ``fromItemsSpec_proven },
  { id := "dict-view-new", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDictView_New", "dict_keys_impl", "dict_items_impl", "dict_values_impl", "dictview_mapping"]
    statement := "_PyDictView_New(NULL) is SystemError; on an object that is neither a dict nor a frozendict it is TypeError('<view type>() requires a dict argument, not <type>') before allocating; a failed allocation is the result; otherwise the view of that kind over that very dict. d.keys(), d.items(), d.values() fail only with the allocation and otherwise give a keys, an items and a values view (dict_keys, dict_items, dict_values) respectively, over the dict itself; view.mapping is PyDictProxy_New of the view's own dict."
    source := "dictobject.c:6434-6465, :7010-7014, :7122-7126, :7212-7216", status := .proven
    prop := ``ViewNewBody, thm := some ``viewNewBody_proven },
  { id := "dict-view-reads", pyFile := "Objects/dictobject.c", pyFns := ["dictview_len", "dictkeys_contains"]
    statement := "For every key protocol: len(view) is 0 without a dict and otherwise ma_used of the dict as it is now, its number of items for a well-formed dict or frozendict, combined or split; key in d.keys() is False without a dict and otherwise exactly key in d on the dict now (same result, same effect: a failing hash reworded by dict_unhashable_type, a raising __eq__, a mutating __eq__); for an honest protocol and a well-formed dict, whether the dict holds the key, the dict unchanged."
    source := "Doc/library/stdtypes.rst dictionary view objects ('they provide a dynamic view on the dictionary's entries'); dictobject.c:6424-6431, :6602-6608, :5234-5244", status := .proven
    prop := ``ViewReadsSpec, thm := some ``viewReadsSpec_proven },
  { id := "dict-getitemref-lockheld", pyFile := "Objects/dictobject.c",
    pyFns := ["_PyDict_GetItemRef_KnownHash_LockHeld", "_PyDict_GetItemRef_Unicode_LockHeld"]
    statement := "For every key protocol: _PyDict_GetItemRef_KnownHash_LockHeld never calls __hash__, gives a failing lookup's exception (-1) in the state it left, and otherwise the value found (1) or none (0) in that state; _PyDict_GetItemRef_Unicode_LockHeld gives a failing hash reworded by dict_unhashable_type in the state the hash left, and otherwise is the known-hash reader under that hash. For an honest protocol and a well-formed dict, combined or split, both give the value held for the key or none, the dict unchanged."
    source := "comments at dictobject.c:2510-2513, :2533-2536 ('Returns 1 if the key is present, 0 if the key is missing, and -1 if an exception occurred'); dictobject.c:2515-2531, :2584-2609", status := .proven
    prop := ``GetItemRefLockHeldSpec, thm := some ``getItemRefLockHeldSpec_proven },
  { id := "dict-store-subscript-fail", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_StoreSubscript"]
    statement := "For every key protocol, branch by branch: d[key] = v and del d[key] with a failing __hash__ raise its exception (an exact TypeError rewritten by dict_unhashable_type) in the state __hash__ left; with a hash, del gives a failing lookup's exception, KeyError(key) on a miss, and delitem_common on a hit, each in the state the lookup left; the store inserts by insert_to_emptydict on the empty keys, and otherwise (unless a split table meets an exact str) gives the lookup's failure or hands its answer to the tail of insertdict in the state it left."
    source := "dictobject.c:3797-3803, :2442-2460, :2735-2760, :2926-2967, :2000-2049; checked on 3.15.2: d[[]] = 1 and del d[[]] raise TypeError: cannot use 'list' as a dict key (unhashable type: 'list') with d == {}; a raising __eq__ passes through on a combined and on a split (instance __dict__) table", status := .proven
    prop := ``StoreSubscriptFailure, thm := some ``storeSubscriptFailure_proven },
  { id := "dict-keys-string-lookup", pyFile := "Objects/dictobject.c",
    pyFns := ["unicodekeys_lookup_unicode", "check_keys_unicode", "hash_unicode_key", "unicodekeys_lookup_split",
      "_PyDictKeys_StringLookup", "_PyDictKeys_StringLookupAndVersion", "_PyDictKeys_StringLookupSplit"]
    statement := "For every key protocol and keys object: _PyDictKeys_StringLookup and _PyDictKeys_StringLookupAndVersion answer DKIX_ERROR (-3, no exception) for a key that is not an exact str or a general keys object, without writing the version or touching the counter; _PyDictKeys_StringLookupSplit answers DKIX_ERROR when there is no cached hash and hashing fails. For an honest protocol, well-placed unicode or split keys and an exact str key (its cached hash, if any, being its hash): all of them, and unicodekeys_lookup_unicode and unicodekeys_lookup_split under the key's hash, answer the index of the entry whose key equals it, or DKIX_EMPTY when there is none; the AndVersion variant also gives the keys version _PyDictKeys_GetVersionForCurrentState gives."
    source := "comment at dictobject.c:1262-1267; dictobject.c:440-444, :1175-1179, :1215-1310", status := .proven
    prop := ``StringLookupSpec, thm := some ``stringLookupSpec_proven },
  { id := "dict-keys-version", pyFile := "Objects/dictobject.c",
    pyFns := ["get_next_dict_keys_version", "_PyDictKeys_GetVersionForCurrentState",
      "_PyDict_GetKeysVersionForCurrentState", "_PyDict_ClearKeysVersionLockHeld"]
    statement := "For every counter and keys object: a keys object with a version keeps it and nothing changes; one without gets the counter's value stored in it and the counter goes up by one as a uint32_t; a counter at 0 gives 0 and stays 0; asking twice answers the same, the second time changing nothing; two keys objects without a version asked in turn get different nonzero versions while the counter is below 2**32 - 1; the counter at 2**32 - 1 hands that out and is exhausted. _PyDict_GetKeysVersionForCurrentState is that on the dict's keys (shared keys of a split table), and _PyDict_ClearKeysVersionLockHeld sets the version to 0 and changes nothing else (every other field of the dict, the keys' entries and indices, a split table's values unchanged), so the next request takes a new one from the counter."
    source := "dictobject.c:5106-5113, :8102-8148; Include/internal/pycore_dict_state.h:15, :23", status := .proven
    prop := ``KeysVersionSpec, thm := some ``keysVersionSpec_proven },
  { id := "dict-insert-split-key", pyFile := "Objects/dictobject.c", pyFns := ["insert_split_key", "split_keys_entry_added"]
    statement := "For every key protocol, shared keys, exact str key and hash: when unicodekeys_lookup_unicode finds the key or dk_usable <= 0, insert_split_key answers that index (or DKIX_EMPTY) with the keys untouched; on a miss with room it appends at the slot find_empty_slot gives (its failure the result): the index table gets dk_nentries there, the new entry holds the key and hash, split_keys_entry_added takes one from dk_usable and adds one to dk_nentries, earlier entries are kept, dk_version becomes 0, and the answer is the new index."
    source := "dictobject.c:265-269, :1911-1940", status := .proven
    prop := ``InsertSplitKeySpec, thm := some ``insertSplitKeySpec_proven },
  { id := "dict-index-switch", pyFile := "Objects/dictobject.c", pyFns := ["dictkeys_get_index", "dictkeys_set_index"]
    statement := "For every keys object of fewer than 2**64 slots, with the width switch mirrored (int8 below 2**8 slots, int16 below 2**16, int64 from 2**32, int32 otherwise) and STORE_INDEX truncating to that width: dictkeys_set_index then dictkeys_get_index gives back every index a slot can hold (DKIX_DUMMY, DKIX_EMPTY and every entry index below USABLE_FRACTION(DK_SIZE)), so nothing is truncated and the model's plain index storage agrees with C; and DK_SIZE slots of the width read are exactly the 2**dk_log2_index_bytes bytes new_keys_object allocates."
    source := "asserts at dictobject.c:551, :555, :564; dictobject.c:20-37, :517-567, :803-816", status := .proven
    prop := ``IndexSwitchSpec, thm := some ``indexSwitchSpec_proven },
  { id := "dict-new-values", pyFile := "Objects/dictobject.c", pyFns := ["new_values", "values_size_from_count"]
    statement := "For every allocator and capacity: new_values asks PyMem_Malloc for exactly values_size_from_count(size) bytes and answers NULL when that allocation fails; otherwise it answers that block with capacity size (size < 256, the assert), no insertion order, not embedded, and the slots and the valid byte left as the block held them (this body does not initialise them; new_dict_with_shared_keys sets the slots to NULL). For a capacity 1 <= count <= 120 (the asserts), values_size_from_count is (count + 1) pointers followed by a suffix rounded up to a pointer multiple that holds the count one-byte insertion-order entries: at least count bytes, fewer than count + 8, under 128."
    source := "dictobject.c:866-891, :975-982; Include/internal/pycore_dict.h:257-263; Include/pymacro.h _Py_SIZE_ROUND_UP", status := .proven
    prop := ``NewValuesSpec, thm := some ``newValuesSpec_proven },
  { id := "dict-clone-combined-keys", pyFile := "Objects/dictobject.c", pyFns := ["clone_combined_dict_keys"]
    statement := "For every allocator, identity and keys object: clone_combined_dict_keys asks PyMem_Malloc for exactly _PyDict_KeysSize bytes and is MemoryError when that fails; otherwise the clone is the keys object (size, kind, dk_usable, index table, entries) under a new identity with dk_version 0, so the next version handed out for it is never the original's while the counter is above it; it is the keys object of dict.copy's fast path."
    source := "comment at dictobject.c:1007-1009 ('The keys version must be unique per keys object'); dictobject.c:987-1050", status := .proven
    prop := ``CloneKeysSpec, thm := some ``cloneKeysSpec_proven },
  { id := "dict-new-keys-for-class", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_NewKeysForClass"]
    statement := "For every key protocol, hash cache and __static_attributes__: when new_keys_object fails and no attribute is an exact str with a cached hash, the answer is NULL with no exception; when it succeeds, for an honest protocol, the keys are well-formed shared keys (SharedOK) whose every entry is a static attribute that is an exact str with a cached hash, and every such attribute is in them unless they are full; exactly, the entries are those attributes in tuple order, each kept once (the first of equal ones), up to SHARED_KEYS_MAX_SIZE (30), the walk ending at the first new one that does not fit; dk_usable is 30 minus their number and the table has 2**6 slots."
    source := "comment at dictobject.c:7229-7230; Doc/reference/datamodel.rst __static_attributes__; dictobject.c:7231-7259; difftest: _testinternalcapi.get_object_dict_values and how many attributes the first instance holds inline", status := .proven
    prop := ``NewKeysForClassSpec, thm := some ``newKeysForClassSpec_proven },
  { id := "dict-new-keys-for-class-null", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_NewKeysForClass"]
    statement := "_PyDict_NewKeysForClass never crashes, whatever the allocator does."
    source := "invariant (no crash); comment at dictobject.c:7229-7230 ('Returns NULL if cannot allocate a new PyDictKeysObject')", status := .refuted
    prop := ``NewKeysForClassNoCrash, thm := some ``newKeysForClassNoCrash_refuted
    bug := some "dictset-newkeysforclass-null-keys"
    notes := "When new_keys_object fails, keys is NULL but the __static_attributes__ loop still runs; the first exact str with a cached hash reaches insert_split_key(NULL, ...). Known: gh-153182 (closed); main rewrote the function to return early." },
  { id := "dict-init-inline-values", pyFile := "Objects/dictobject.c", pyFns := ["_PyObject_InitInlineValues"]
    statement := "For every shared keys object: the keys give up one usable slot while more than one is left and are otherwise unchanged; the instance has no dict and valid, embedded inline values in no order, every slot NULL, with exactly shared_keys_usable_size of the keys afterwards slots (below 256); its __dict__ counts as empty."
    source := "dictobject.c:7261-7295", status := .proven
    prop := ``InitInlineSpec, thm := some ``initInlineSpec_proven },
  { id := "dict-materialize-managed", pyFile := "Objects/dictobject.c",
    pyFns := ["make_dict_from_instance_attributes", "_PyObject_MaterializeManagedDict_LockHeld",
      "_PyObject_MaterializeManagedDict", "ensure_managed_dict"]
    statement := "For every allocation outcome and instance state: an attached dict is the answer, nothing changing; with none and valid inline values, a failed allocation is the error with the pointer NULL, and otherwise the dict holds the instance's own inline values and the shared keys with ma_used the number of attributes, a well-formed split dict, published, the same dict answered next time; with invalid inline values materializing gives an empty PyDict_New() and ensure_managed_dict new_dict_with_shared_keys, which asks for values_size_from_count(shared_keys_usable_size) bytes (MemoryError) and then the object, and gives an empty split dict with every slot NULL."
    source := "Doc/reference/datamodel.rst object.__dict__; dictobject.c:970-984, :7297-7358, :7994-8024; difftest: o.__dict__, vars, copies and dict operations on it, o.__getstate__()", status := .proven
    prop := ``MaterializeSpec, thm := some ``materializeSpec_proven },
  { id := "dict-generic-get-dict", pyFile := "Objects/dictobject.c", pyFns := ["ensure_nonmanaged_dict", "PyObject_GenericGetDict"]
    statement := "For every allocation outcome and object: PyObject_GenericGetDict is ensure_managed_dict for a managed dict; AttributeError('This object has no __dict__') with nothing changed when there is no __dict__ slot; otherwise the slot's dict, or a new one published in it (PyDict_New(), an empty dict, without cached keys; new_dict_with_shared_keys with them), a failure leaving the slot NULL."
    source := "dictobject.c:8026-8074; difftest: a function object's __dict__", status := .proven
    prop := ``GenericGetDictSpec, thm := some ``genericGetDictSpec_proven },
  { id := "dict-instance-dict-empty", pyFile := "Objects/dictobject.c", pyFns := ["_PyObject_IsInstanceDictEmpty"]
    statement := "For every object state: no __dict__ slot is empty; a dict (managed or in the slot) is empty when ma_used is 0, no dict being empty; valid inline values well formed with n attributes are empty exactly when n = 0, which is when the dict they would materialize is empty."
    source := "Objects/typeobject.c:7991-7999 (object.__getstate__ gives None for an empty instance dict); dictobject.c:7669-7701; difftest: o.__getstate__()", status := .proven
    prop := ``IsInstanceDictEmptySpec, thm := some ``isInstanceDictEmptySpec_proven },
  { id := "dict-setitem-lockheld", pyFile := "Objects/dictobject.c", pyFns := ["_PyDict_SetItem_LockHeld", "_PyObjectDict_SetItem"]
    statement := "For every key protocol and object: _PyDict_SetItem_LockHeld refuses a non-dict with SystemError and a frozendict with TypeError (item deletion / item assignment) before hashing; on a dict a store is PyDict_SetItem and a deletion PyDict_DelItem exactly, so on a well-formed split dict with an honest protocol a store does assocSet (or MemoryError for a table too big) and a deletion assocDel, a missing key raising KeyError with the dict unchanged; _PyObjectDict_SetItem stores into the slot's dict, made first by ensure_nonmanaged_dict, whose failure is the answer; with the slot empty and no cached keys, for an honest protocol, the new dict is published and holds exactly the item (f.x = v gives f.__dict__ == {x: v}), and a deletion raises KeyError leaving the new empty dict in the slot; with the slot empty and cached keys (a heap type with a managed dict but no inline values, class C(int): the first c.x = v), a failing new_values is MemoryError with the slot left NULL, and otherwise, for an honest protocol and well-formed shared keys, new_dict_with_shared_keys(cached) is published in the slot and holds exactly the item (c.__dict__ == {'x': v})."
    source := "dictobject.c:7360-7388, :8026-8055, :8076-8094; difftest: setattr/delattr/getattr/__dict__ on a function object and on an instance of an int subclass", status := .proven
    prop := ``SetItemLockHeldSpec, thm := some ``setItemLockHeldSpec_proven },
  { id := "dict-try-get-instance-attr", pyFile := "Objects/dictobject.c", pyFns := ["_PyObject_TryGetInstanceAttribute"]
    statement := "For every key protocol, hash cache and instance state: invalid inline values answer 'look in the dict'; for valid ones, an honest protocol, an exact str name and well-placed split keys, the answer is the slot under the shared key equal to the name (NULL: absent), or absent when no shared key equals it."
    source := "comment at dictobject.c:7588-7589 ('Attempts to get an instance attribute from the inline values'); dictobject.c:7589-7667; difftest: getattr", status := .proven
    prop := ``TryGetSpec, thm := some ``tryGetSpec_proven },
  { id := "dict-store-instance-attr", pyFile := "Objects/dictobject.c",
    pyFns := ["store_instance_attr_lock_held", "store_instance_attr_dict", "_PyObject_StoreInstanceAttribute"]
    statement := "For every key protocol, hash cache, allocation outcome and instance state, branch by branch: invalid inline values send the store to the dict (attached, or made by PyObject_GenericGetDict, whose failure is the answer); a dict not on the inline values gets _PyDict_SetItem_LockHeld; a name not an exact str, with no dict, goes into a dict made from the inline values that is published only if the store succeeds. For an honest protocol and an exact str name on valid inline values with well-formed shared keys and at least shared_keys_usable_size slots, where the keys hold the name or have room: setattr succeeds, the values stay valid and the inline read then answers the value; delattr of a name with no value raises AttributeError('<type>' object has no attribute '<name>'), <type> the tp_name cut by %.100s to the whole characters whose UTF-8 fits in 100 bytes, and changes no slot; with an attached dict on the inline values, the name has one slot j and a store that does not fail writes exactly j: a value into an empty slot is appended to the insertion order and adds one to ma_used, an overwrite keeps both, and deleting a present attribute empties j, removes it from the order and takes one from ma_used. For a name that is not an exact str, whose __hash__ and __eq__ may raise: a raising __hash__ fails the store and the deletion with dict_unhashable_type's exception, and a raising lookup (__eq__ against a shared key of equal hash) with its exception, with no dict published when none was attached. The DKIX_EMPTY store that succeeds (a str-subclass name, or an exact str the full shared keys lack, e.g. the 31st attribute), for an honest protocol, well-formed inline values and capacity < 256: with no dict attached, the dict made from the inline values is published in the managed dict pointer and holds the attributes with the item stored (assocSet); with the inline dict attached, it stays published and holds what it held with the item stored."
    source := "Doc/library/functions.rst setattr/getattr ('setattr(x, \"foobar\", 123) is equivalent to x.foobar = 123'); dictobject.c:7390-7555; difftest: setattr, delattr, getattr on instances (up to 40 names, past the 30 shared keys), names of str subclasses whose __hash__ or __eq__ raises", status := .proven
    prop := ``StoreInstanceSpec, thm := some ``storeInstanceSpec_proven
    notes := "Scope: the name's callbacks act on the dict only; re-entry into the instance is the open entry dict-store-instance-attr-reentry." },
  { id := "dict-store-instance-attr-reentry", pyFile := "Objects/dictobject.c",
    pyFns := ["store_instance_attr_lock_held"]
    statement := "The model can express a str-subclass attribute name's __hash__ or __eq__, run by store_instance_attr_lock_held on its non-exact path before the dict made from the inline values is published, acting on the instance itself: some failing store leaves the instance changed."
    source := "dictobject.c:7430-7444 (the unpublished dict, published at :7442); scope limit of Proto", status := .open
    prop := ``StoreInstanceReentry
    notes := "Open, a scope limit: Proto's __hash__/__eq__ act only on the dict being probed (σ = PyDict), so the mirror cannot express a callback that re-enters obj, e.g. materializing obj.__dict__ before the unpublished dict is published over it at :7442. StoreInstanceSpec covers the callbacks raising; modelling re-entry needs callbacks with effects on ObjSt. What CPython does under such re-entry was not investigated." },
  { id := "dict-set-managed-dict", pyFile := "Objects/dictobject.c",
    pyFns := ["clear_inline_values", "set_dict_inline_values", "_PyObject_SetManagedDict", "detach_dict_from_object",
      "PyObject_ClearManagedDict", "_PyDict_DetachFromObject"]
    statement := "For every allocator, instance state and new dict: without inline values the pointer is replaced or cleared; with no dict yet the new one is published and valid inline values become invalid with every slot NULL; a dict not on the inline values is replaced unchanged; the dict on them is detached first: if copy_values cannot allocate values_size_from_count(capacity), o.__dict__ = new raises MemoryError with nothing changed and freeing reports an unraisable MemoryError and empties that dict; otherwise the old dict keeps every slot and the insertion order in a non-embedded copy, the inline values are invalidated and cleared, and the pointer holds the new dict or NULL."
    source := "Doc/reference/datamodel.rst object.__dict__; Doc/c-api/object.rst PyObject_ClearManagedDict; dictobject.c:7728-7750, :7827-7992; difftest: o.__dict__ = {...}, del o.__dict__", status := .proven
    prop := ``SetManagedDictSpec, thm := some ``setManagedDictSpec_proven },
  { id := "set-or-slot", pyFile := "Objects/setobject.c",
    pyFns := ["set_or"]
    statement := "For every key protocol and operand: s.__or__(x) is NotImplemented when either operand is not a set (nothing runs); otherwise set_copy(self), whose failure is the result; s | s is that copy; otherwise the copy updated by set_merge_lock_held over the other set's table (never its __iter__), the result or the exception in the state it left."
    source := "setobject.c:1673-1693; difftest dictset_set315_diff.py (s5_or with set, subclass, dict, list, generator, int operands)", status := .proven
    prop := ``SetOrSlotBody, thm := some ``setOrSlotBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) accepting any iterable like set.union: {1}.__or__([1]) is NotImplemented (probe, difftest s5_or 'NI'); (2) iterating a set subclass operand through its __iter__: SSub operands with a different __iter__ agree only with the table merge (difftest 'S' args); (3) returning self instead of a new set: the digest shows slot 0 unchanged and slot 2 the union." },
  { id := "set-ior-slot", pyFile := "Objects/setobject.c",
    pyFns := ["set_ior"]
    statement := "For every key protocol and operand: s.__ior__(x) is NotImplemented unless x is a set; otherwise set_update_internal(so, x), a set_merge_lock_held over x's table, returning so itself or the exception in the state the merge left."
    source := "setobject.c:1695-1706; difftest dictset_set315_diff.py (s5_ior)", status := .proven
    prop := ``SetIorSlotBody, thm := some ``setIorSlotBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) set.__ior__({1}, [2]) accepting a list: it is NotImplemented (probe q); (2) returning a new set: difftest s5_ior asserts the result is s; (3) dropping the partial update on a failing __eq__: digest after ValueError('eq') agrees only with the state the merge left." },
  { id := "set-union-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_union_impl"]
    statement := "For every key protocol and argument list: the copy of so, whose failure is the result; then each argument in order, so itself skipped, anything else set_update_local on the result with so reachable, the first failure ending the loop in the state it left."
    source := "setobject.c:1646-1671; difftest dictset_diff.py and difftest dictset_set315_diff.py (sunion with 0-3 mixed arguments)", status := .proven
    prop := ``SetUnionBody, thm := some ``setUnionBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) updating so in place: s.union(s) is a new set, not s (probe l); (2) stopping at the first argument: sunion with 2-3 args; (3) swallowing a generator's ValueError('stop'): the difftest sees it raised." },
  { id := "set-swap-bodies", pyFile := "Objects/setobject.c",
    pyFns := ["set_swap_bodies"]
    statement := "set_swap_bodies seen from a, the set that stays: it takes b's fill, used, mask and table, keeps its identity, type and reachable sets, and its hash is b's when both are frozensets, otherwise -1."
    source := "setobject.c:1511-1568", status := .proven
    prop := ``SetSwapBodiesSpec, thm := some ``setSwapBodiesSpec_proven
    notes := "Wrong functions rejected on 3.15.2: (1) keeping a's table: s &= t changes s (difftest siand/s5_iand digests); (2) taking b's identity: s &= t leaves s the same object (difftest s5_iand returns s); (3) keeping a's table size: __sizeof__ after intersection_update of a 712-byte set down to a few items is 200 in the digest. The hash conjunct for two frozensets is unreachable from Python (no in-place op on a frozenset) and checked only against the source." },
  { id := "set-and-slot", pyFile := "Objects/setobject.c",
    pyFns := ["set_and"]
    statement := "For every key protocol and operand: s.__and__(x) is NotImplemented unless both are sets; otherwise set_intersection(so, x), the result or its failure."
    source := "setobject.c:1866-1879; difftest dictset_set315_diff.py (s5_and)", status := .proven
    prop := ``SetAndSlotBody, thm := some ``setAndSlotBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) accepting a tuple: {1}.__and__((1,)) is NotImplemented (probe y); (2) returning so: slot 2 receives the new set (digest); (3) always the empty set: s5_and of overlapping sets gives the common keys." },
  { id := "set-intersection-update-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_intersection_update", "set_iand"]
    statement := "For every key protocol and operand: intersection_update is set_intersection(so, other), its failure the result with nothing swapped, otherwise that result's body swapped into so; set_iand is NotImplemented for a non-set and otherwise that, returning so."
    source := "setobject.c:1828-1839, :1881-1898; difftest dictset_set315_diff.py (s5_iand), dictset_diff.py (sinterupd, siand)", status := .proven
    prop := ``SetIntersectionUpdateBody, thm := some ``setIntersectionUpdateBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) clearing so or applying part of the result on failure: s = {1, 2}; s.intersection_update(g) with g yielding 1 then raising leaves {1, 2} (probe); (2) set_iand accepting a list: s5_iand with 'l' is NotImplemented; (3) leaving so's table: the digest shows the intersection." },
  { id := "set-intersection-multi-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_intersection_multi_impl", "set_intersection_update_multi_impl"]
    statement := "For every key protocol and argument list: none is set_copy(so); otherwise set_intersection with the first and then with each further argument on the last result, the first failure the result; the update form swaps the result's body into so or fails with nothing swapped."
    source := "setobject.c:1801-1826, :1849-1864; dictset_diff.py (sinter, sinterupd with 0-3 arguments)", status := .proven
    prop := ``SetIntersectionMultiBody, thm := some ``setIntersectionMultiBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) returning so for no arguments: s.intersection() is not s (probe); (2) intersecting only the first argument: sinter with 2-3 args; (3) the update leaving a partial result on failure: sinterupd with a raising generator leaves so unchanged." },
  { id := "set-diff-update-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_difference_update_internal"]
    statement := "For every key protocol, argument and iterator script: so == other clears so; a set is walked by its table (intersection first when it is more than eight times larger), each entry discarded with its stored hash; anything else is iterated with set_discard_key; then dummies are purged; each failure is the result in the state it left."
    source := "setobject.c:1970-2029; dictset_diff.py (sdiffupd, sisub) and difftest dictset_set315_diff.py (s5_isub)", status := .proven
    prop := ``SetDiffUpdateBody, thm := some ``setDiffUpdateBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) treating s.difference_update(s) as a no-op: it empties s (probe g3); (2) iterating a set subclass through its __iter__: 'S' args agree only with the table walk; (3) resizing whenever a dummy exists: set(range(100)).difference_update(range(90)) keeps 8392 bytes, 90 dummies being under mask/4 = 127 (probe)." },
  { id := "set-diff-update-multi-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_difference_update_impl"]
    statement := "For every key protocol and argument list: each argument in order through set_difference_update_internal, the first failure the result."
    source := "setobject.c:2039-2057; dictset_diff.py (sdiffupd with 0-3 arguments)", status := .proven
    prop := ``SetDiffUpdateMultiBody, thm := some ``setDiffUpdateMultiBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) only the first argument, (2) continuing after a failure, (3) rolling back on failure: s = {1, 2, 3}; s.difference_update([1], g, [3]) with g yielding 2 then raising leaves s == {3} (probe), which each of the three gets wrong." },
  { id := "set-difference-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_copy_and_difference_untracked", "set_difference_untracked", "set_difference_multi_impl"]
    statement := "For every key protocol, argument and script: copy-and-difference for a non-set non-exact-dict argument or one under a quarter of so's size; otherwise a new base-type set of so's keys that the dict (_PyDict_Contains_KnownHash) or the other set does not hold, walked by set_next with stored hashes; the multi form is a copy for no argument, else the first difference then difference_update with each further argument, first failure the result."
    source := "setobject.c:2059-2190; dictset_diff.py (sdiff), difftest dictset_set315_diff.py (s5_sub, frozendict slot 2 via fz ops)", status := .proven
    prop := ``SetDifferenceBody, thm := some ``setDifferenceBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) treating a dict by its values or items: {1,2}.difference({1:2}) is {2} (probe x); (2) always copy-and-difference, which iterates the dict and hashes each key through set_discard_key: {H(1)}.difference({H(1): 1, H(2): 2}) makes no __hash__ call (probe, a counting __hash__); (3) subtracting only the first argument: sdiff with 2-3 args." },
  { id := "set-sub-slot", pyFile := "Objects/setobject.c",
    pyFns := ["set_sub", "set_isub"]
    statement := "For every key protocol and operand: NotImplemented unless the operands are sets (set_isub tests only other); then set_difference_untracked, or set_difference_update_internal returning so; a failure is the result."
    source := "setobject.c:2192-2224; difftest dictset_set315_diff.py (s5_sub, s5_isub)", status := .proven
    prop := ``SetSubSlotBody, thm := some ``setSubSlotBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) accepting a dict: {1} - {1: 2} is a TypeError, {1}.__sub__([1]) NotImplemented (probe x); (2) s -= s as a no-op: it empties s (probe g2); (3) __isub__ returning a new set: s5_isub asserts the result is s." },
  { id := "set-sym-update-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_symmetric_difference_update_dict", "set_symmetric_difference_update_impl", "set_ixor"]
    statement := "For every key protocol and argument: so ^ so clears so; an exact dict or frozendict is walked with stored hashes, each key discarded or else added; another set is stepped through by its table; anything else first becomes a new base-type set, whose failure changes nothing; set_ixor is NotImplemented for a non-set."
    source := "setobject.c:2226-2334, :2377-2391; dictset_diff.py (ssymupd, sixor) and difftest dictset_set315_diff.py (s5_ixor, frozendict operands)", status := .proven
    prop := ``SetSymUpdateBody, thm := some ``setSymUpdateBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) s ^= s as a no-op: it empties s (probes g1, g4); (2) applying a non-set argument item by item: s = {1}; s.symmetric_difference_update(g) with g yielding 2 then raising leaves s == {1} (probe); (3) set_ixor accepting a list: s5_ixor 'l' is NotImplemented." },
  { id := "set-sym-diff-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_symmetric_difference_impl", "set_xor"]
    statement := "For every key protocol and argument: a new base-type set filled from other by set_update_lock_held, then symmetric-difference-updated with so's live table; set_xor is NotImplemented unless both are sets."
    source := "setobject.c:2347-2375; dictset_diff.py (ssym, sxor) and difftest dictset_set315_diff.py (s5_xor)", status := .proven
    prop := ``SetSymDiffBody, thm := some ``setSymDiffBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) the union: {1,2}.symmetric_difference([2,3]) is {1,3} (probe y); (2) set_xor accepting a list: {1}.__xor__([1]) is NotImplemented; (3) a result in so's order rather than other-first: the digest's element order agrees only with the fill-from-other order." },
  { id := "set-issubset-superset-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_issubset_impl", "set_issuperset_impl"]
    statement := "For every key protocol, argument and script: issubset with a set is False when so is larger, else set_next over so with set_contains_entry in the other, False at the first miss; with anything else, the size of set_intersection(so, other) against so's size after; issuperset with a set is issubset reversed, otherwise iterate other with set_contains_key, False at the first item not held, an iterator error the result."
    source := "setobject.c:2403-2477; dictset_diff.py (ssubset, ssuper with sets, lists, generators, subclass instances)", status := .proven
    prop := ``SetIssubsetSupersetBody, thm := some ``setIssubsetSupersetBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) issuperset draining the iterator before answering: {1}.issuperset(g) with g yielding 2 then raising is False (probe e1); (2) issubset via set(other) first: {1}.issubset(g) where g yields 1 then raises is True, since the intersection stops once complete (probe f2); (3) always propagating the iterator error: e1 again." },
  { id := "set-issuperset-iter-refines", pyFile := "Objects/setobject.c",
    pyFns := ["set_issuperset_impl"]
    statement := "For an honest key protocol and a well-formed set, issuperset of an iterable: a failed __iter__ is the result; an item the set does not hold answers False before any later failure; otherwise the iterator's exception if any, else True; the set does not change."
    source := "set.issuperset docstring; setobject.c:2456-2476", status := .proven
    prop := ``SetIssupersetIterRefines, thm := some ``setIssupersetIterRefines_proven
    notes := "Wrong functions rejected on 3.15.2: (1) True on an empty set regardless of failure: {1}.issuperset(g([1])) raises ValueError (probe e2); (2) False only after the iterator ends: probe e1; (3) changing the set: digest after ssuper." },
  { id := "set-richcompare-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_richcompare"]
    statement := "For every key protocol and operand: NotImplemented unless w is a set; == is False for different sizes or two different cached hashes, else issubset; != negates ==; <= issubset, >= issuperset; < False unless smaller, else issubset; > False unless larger, else issuperset."
    source := "setobject.c:2479-2521; difftest dictset_set315_diff.py (s5_cmp with every operand kind), dictset_diff.py (scmp)", status := .proven
    prop := ``SetRichcompareBody, thm := some ``setRichcompareBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) comparing with a list: {1}.__eq__([1]) is NotImplemented (probe r); (2) < as <=: {1} < {1} is False (probe r); (3) == by type: {1} == frozenset({1}) is True." },
  { id := "set-add-entry-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_add_entry"]
    statement := "For every key protocol, hash and reference count: set_add_entry takes a new reference to the key and hands it to set_add_entry_takeref; the set half is the takeref walk's; a comparison that raises, and a walk ending at an equal key, drop that reference, leaving the count where it was; for an honest protocol on a well-formed set a held key changes nothing (count included) and any other key is added (or MemoryError for a table too big) with the count one higher."
    source := "setobject.c:252-343; difftest dictset_set315_diff.py (s5_add reports sys.getrefcount(key) after minus before); probe: s.add(new) +1, s.add(held) 0, adding 10**30 to {10**30} 0, a failed comparison 0"
    status := .proven
    prop := ``SetAddEntryBody, thm := some ``setAddEntryBody_proven
    notes := "Reference counts are modelled only here and in set-add-takeref-body / set-add-body (RM: the set state with the count of references to the key taken or dropped). Wrong functions rejected on 3.15.2: (1) no Py_NewRef (stealing, as _PySet_AddTakeRef): s.add(x) for a new x would leave sys.getrefcount(x) unchanged, it is +1 (probe, difftest s5_add); (2) Py_NewRef but no drop at found_active: s.add(x) when x is held would give +1, it is 0; (3) no drop at comparison_error: adding a key whose comparison raises leaves the count where it was (probe 'add cmp error 0'); (4) a duplicate slot for an equal key: adding 10**30 to {10**30} keeps len 1." },
  { id := "set-add-takeref-body", pyFile := "Objects/setobject.c",
    pyFns := ["_PySet_AddTakeRef"]
    statement := "For every key protocol and reference count: _PySet_AddTakeRef steals the caller's reference; a failed __hash__ is set_unhashable_type's exception with that reference dropped (count one lower); otherwise set_add_entry_takeref with it, no new one taken, so a raising comparison drops it; for an honest protocol on a well-formed set a held key leaves the set unchanged and the count one lower, any other key is added (or MemoryError) and the count is unchanged."
    source := "setobject.c:361-373, :252-335; Python/bytecodes.c:1389, :2559 (BUILD_SET, SET_ADD); probe: {x for _ in range(3)} and {x, x, x} raise sys.getrefcount(x) by 1, {u for _ in range(1)} with an unhashable u by 0, a comprehension whose comparison raises by 0"
    status := .proven
    prop := ``SetAddTakeRefBody, thm := some ``setAddTakeRefBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) not stealing (set_add_key's handling): {x for _ in range(3)} would raise the count by 3 (the comprehension's own references kept), it is 1 (probe setcomp); (2) no Py_DECREF on a failed hash: {u for _ in range(1)} for an unhashable u would leak one, the count is unchanged (probe); (3) a bare TypeError: the message is \"cannot use 'U' as a set element (unhashable type: 'U')\" (probe); (4) keeping the reference after a raising comparison: count unchanged (probe 'setcomp cmp error 0')." },
  { id := "set-add-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_add_impl"]
    statement := "For every key protocol and reference count: set.add(key) is set_add_key: __hash__ first, its failure set_unhashable_type's exception in the state it left with no reference touched, otherwise set_add_entry with that hash; the set half is set_add_key's model; for an honest protocol on a well-formed set a held key changes nothing (count included), any other key is added (or MemoryError for a table too big) and sys.getrefcount(key) goes up by one; the result is None."
    source := "setobject.c:2535-2542, :600-609, :337-343; difftest dictset_set315_diff.py (s5_add with the refcount change), dictset_diff.py (sadd)"
    status := .proven
    prop := ``SetAddImplBody, thm := some ``setAddImplBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) a bare TypeError from __hash__: {1}.add([]) gives \"cannot use 'list' as a set element (unhashable type: 'list')\" (probe); (2) stealing the reference: s.add(x) for a new non-immortal x raises sys.getrefcount(x) by 1 (difftest s5_add, probe); (3) adding a duplicate of an equal key: 1, 1.0 and True give one element in the digest; (4) dropping the caller's reference on a failed hash: set().add(u) for an unhashable u leaves the count unchanged (probe)." },
  { id := "set-remove-discard-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_remove_impl", "set_discard_impl"]
    statement := "For every key protocol: set_discard_key first; a failure that is a TypeError (or subclass) for a set key is retried with frozenset_hash_impl of its body as it stands, any other failure is the result; not found, remove raises KeyError(key) and discard does nothing; for an honest protocol a held key goes and the set is otherwise unchanged."
    source := "setobject.c:2640-2700; dictset_diff.py (srem, sdisc with set keys and TypeError subclasses)", status := .proven
    prop := ``SetRemoveDiscardBody, thm := some ``setRemoveDiscardBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) no frozenset retry: {frozenset({1})}.remove({1}) succeeds (probe j); (2) discard raising for a missing set key: discard({2}) is None, remove({2}) KeyError({2}) (probe j2); (3) retrying a ValueError from __hash__: the difftest sees it raised." },
  { id := "set-repr-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_repr_lock_held", "set_repr"]
    statement := "For every element repr and set: a failed Py_ReprEnter is the result; a repr already running gives '<type>(...)'; an empty set '<type>()'; otherwise the reprs of the keys in table order, the first failure the result, joined by ', ' in braces, bare for an exact set and inside '<type>(...)' otherwise."
    source := "setobject.c:757-819; difftest dictset_set315_diff.py (s5_repr), earlier probe: '{set(...)}', 'S({1})', 'FS()', 'frozenset({1})'", status := .proven
    prop := ``SetReprBody, thm := some ``setReprBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) '{}' for an empty set: repr(S()) is 'S()' (probe p); (2) braces only for a frozenset: repr(FS([1])) is 'FS({1})' (probe p); (3) sorted keys: s5_repr shows table order, e.g. '{2305843009213693951, 0, K(10)}'." },
  { id := "set-sizeof-body", pyFile := "Objects/setobject.c",
    pyFns := ["set___sizeof___impl"]
    statement := "For every set and basic size: the basic size while the table is the small table, plus (mask + 1) * 16 once it is separate; set's 200 bytes is the digest's sizeOf; after clear it is the basic size."
    source := "setobject.c:2741-2750; difftest dictset_set315_diff.py (s5_sizeof) and every digest", status := .proven
    prop := ``SetSizeofBody, thm := some ``setSizeofBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) proportional to len: set(range(10)) is 712 (probe v), (2) unchanged by clear: a cleared 712-byte set is 200 (probe v2); (3) 200 + 16 * used: 712 = 200 + 32 * 16 for 10 elements." },
  { id := "set-reduce-body", pyFile := "Objects/setobject.c",
    pyFns := ["set___reduce___impl"]
    statement := "For every set, __iter__ and way _PyObject_GetState goes: the keys first (an overriding __iter__'s failure is the result and __getstate__ does not run; set's own lists the table's keys in table order), then the state, whose failure is the result, then (type(so), (keys,), state) with the type read after the state call; the state is a custom __getstate__'s value, or None for an empty instance dict, the dict otherwise, paired (state, slots) when slot attributes are set; a plain set reduces to (type(so), (keys,), None) and changes nothing."
    source := "setobject.c:2710-2731; Objects/typeobject.c:7978-8130; difftest dictset_set315_diff.py (s5_reduce: type name, args tuple, None state); probe: S([1]) -> (S, ([1],), None), with an attribute {'q': 5}, a __slots__ subclass (None, {'w': 3}), custom __getstate__ 'st', a raising __iter__ never calls __getstate__"
    status := .proven
    prop := ``SetReduceBody, thm := some ``setReduceBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) type(so) replaced by set: S([1]).__reduce__()[0] is S (probe, difftest s5_reduce); (2) the keys as a tuple or unwrapped: r[1] is a 1-tuple holding a list (probe); (3) {} or the dict for a set with no attributes: the state is None (difftest), and {'q': 5} once an attribute is set (probe); (4) __getstate__ before the keys: a raising __iter__ leaves it uncalled (probe order ['iter'])." },
  { id := "setiter-reduce-body", pyFile := "Objects/setobject.c",
    pyFns := ["setiter_reduce"]
    statement := "For every set and iterator: an exhausted iterator gives []; one whose set changed size raises RuntimeError('Set changed size during iteration'); a negative len is a ValueError from __length_hint__; otherwise the rest of the table from the iterator's position, in table order; the iterator does not move."
    source := "setobject.c:1067-1085; difftest dictset_set315_diff.py (it_reduce after it_next and mutations)", status := .proven
    prop := ``SetiterReduceBody, thm := some ``setiterReduceBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) the whole set after a next: it_reduce after one next has 2 of 3 elements (probe z); (2) [] after a size change: RuntimeError (difftest it_reduce 311 times); (3) advancing the iterator: it_next after it_reduce agrees." },
  { id := "frozenset-maybe-untrack-body", pyFile := "Objects/setobject.c",
    pyFns := ["_PyFrozenSet_MaybeUntrack"]
    statement := "For every set and _PyObject_GC_MAY_BE_TRACKED: it untracks exactly an exact frozenset none of whose elements may be tracked; a subclass instance is left alone, and one element that may be tracked keeps it."
    source := "setobject.c:1410-1428; difftest dictset_set315_diff.py (s5_fnew reports gc.is_tracked)", status := .proven
    prop := ``FrozensetMaybeUntrackBody, thm := some ``frozensetMaybeUntrackBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) untracking subclass instances: gc.is_tracked(FS([1])) is True (probe u); (2) looking only at the first element: s5_fnew with mixed int and K elements; (3) never untracking: gc.is_tracked(frozenset([1])) is False, frozenset([frozenset()]) True (probe u)." },
  { id := "set-construct-body", pyFile := "Objects/setobject.c",
    pyFns := ["make_new_set_untracked", "make_new_set", "make_new_set_basetype_untracked", "make_new_set_basetype", "make_new_frozenset", "frozenset_new", "frozenset_vectorcall", "set_new", "set_init", "set_vectorcall", "PySet_New", "PyFrozenSet_New", "frozenset_copy_impl"]
    statement := "For every key protocol, shell and argument: make_new_set is the empty shell or set_update_local on it, its failure the result; the base type is an empty exact set or frozenset; make_new_frozenset returns an exact frozenset argument itself and otherwise may untrack the new one; frozenset(...) and set(...) refuse keywords, then more than one argument (with the type's name); frozenset() is a new empty exact frozenset, untracked, frozenset(f) for an exact frozenset f is f, and frozenset(x) otherwise is make_new_set then _PyFrozenSet_MaybeUntrack; set_new ignores its arguments; set_init clears a set that held anything, sets hash -1 and updates from its argument; PyFrozenSet_New always makes a new frozenset; frozenset.copy of an exact frozenset is itself."
    source := "setobject.c:1350-1487, :1612-1620, :2752-2801, :3022-3036; difftest dictset_set315_diff.py (s5_fnew, s5_snew, s5_init with 0-2 arguments and keywords); probes for frozenset_new via subclasses and for PySet_New / PyFrozenSet_New via ctypes.pythonapi", status := .proven
    prop := ``SetConstructBody, thm := some ``setConstructBody_proven
    notes := "frozenset_new (a subclass) is checked by probe only: FS(1,2) 'FS expected at most 1 argument, got 2', FS(x=1) 'frozenset() takes no keyword arguments', a subclass with its own __init__ accepts keywords. Wrong functions rejected on 3.15.2: (1) frozenset(f) copying: it is f, FS(f) is not (probe t); (2) arity before keywords: frozenset(1, 2, x=1) and set(1, 2, x=1) report the keyword (probe); (3) set.__init__ appending: s.__init__() empties s (probe w2). frozenset_vectorcall: (4) an empty frozenset for every call: frozenset([1, 2]) == {1, 2} (difftest s5_fnew); (5) an empty-frozenset singleton or a tracked empty frozenset: frozenset() is frozenset() is False and gc.is_tracked(frozenset()) is False (probe); (6) frozenset(FS([1])) returning the subclass instance: it is a new exact frozenset (probe). PySet_New / PyFrozenSet_New (ctypes.pythonapi): (7) PyFrozenSet_New(f) returning f: it is a new equal frozenset, untracked (probe); (8) PySet_New(f) giving a frozenset: it is set {1, 2}; (9) PySet_New(NULL) failing: it is set()." },
  { id := "set-clear-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_clear_impl", "_PySet_ClearInternal"]
    statement := "For every set: set.clear() and _PySet_ClearInternal run set_clear_internal on it and give no value of their own (None, void); on a well-formed set the result is well formed and empty (used and fill 0, no entries), back on the small table (__sizeof__ the basic 200 bytes), with its identity, kind, type name and reachable sets kept."
    source := "setobject.c:1630-1636, :3059-3063, :645-694; dictset_diff.py (sclear), probe: set(range(100)).clear() returns None, len 0, __sizeof__ 8392 -> 200; {1}.clear() leaves []"
    status := .proven
    prop := ``SetClearBody, thm := some ``setClearBody_proven
    notes := "The Py_DECREFs of the old keys (:684-689) can run __del__, which the finalization scope leaves out. _PySet_ClearInternal is declared extern in Include/internal/pycore_setobject.h, called nowhere else in 3.15.2 and not exported (ctypes.pythonapi has no such symbol), so its wrong functions are rejected through the shared set_clear_internal body that set.clear() runs. Wrong functions rejected on 3.15.2: (1) a no-op on the small table: {1}.clear() leaves an empty set (probe); (2) keeping the malloc'ed table: __sizeof__ after clearing 100 elements is 200 (probe); (3) returning the set: set.clear() returns None (probe); (4) clearing only used: list(s) after clear is [] (probe, digest)." },
  { id := "set-capi-body", pyFile := "Objects/setobject.c",
    pyFns := ["PySet_Size", "PySet_Clear", "PySet_Contains", "PySet_Discard", "_PySet_NextEntry", "_PySet_NextEntryRef", "PySet_Pop", "_PySet_Update"]
    statement := "For every key protocol and argument: each refuses the wrong kind with SystemError and changes nothing (PyAnySet_Check for size, contains and next-entry; PySet_Check for clear, discard, pop and update); otherwise size is used, clear leaves a well-formed empty set with its identity, PySet_Contains hashes with no frozenset retry (a failed hash is set_unhashable_type's exception), discard, pop and update are set_discard_key, set_pop and set_update_internal, and next-entry gives the entries in table order from pos, each once."
    source := "setobject.c:3038-3057, :3065-3176; dictset_diff.py (c_s* through _testlimitedcapi), difftest dictset_set315_diff.py (c_snext via _testinternalcapi.set_next_entry, c_supd via set_update)", status := .proven
    prop := ``SetCapiBody, thm := some ``setCapiBody_proven
    notes := "_PySet_NextEntry differs from _PySet_NextEntryRef only in not taking a reference; the difftest reaches the Ref form. pos is a Nat: a negative pos is an assert in C, not modelled. Wrong functions rejected on 3.15.2: (1) PySet_Contains retrying a set key like set.__contains__: tl.set_contains({frozenset({1})}, {1}) is TypeError (probe i); (2) PySet_Clear/Pop/_PySet_Update accepting a frozenset: SystemError (probes n, o), while PySet_Size accepts it; (3) next-entry wrapping past the end: set_next_entry({1}, 8) and set_next_entry({1}, 1000) are None (probe m)." },
  { id := "set-add-capi-315-body", pyFile := "Objects/setobject.c",
    pyFns := ["PySet_Add"]
    statement := "For every key protocol, key, PyObject_GC_IsTracked(key) and GC flag of anyset on entry: a set (PySet_Check) is set_add_key with the flag kept; otherwise a uniquely referenced frozenset (PyFrozenSet_Check and refcount 1) ends with the flag tracked || (exact frozenset && key tracked), set before set_add_key runs, so a failing hash is set_unhashable_type's exception with that flag and a hash h is set_add_entry(key, h) on the state the hash left; anything else is SystemError (PyErr_BadInternalCall) with nothing changed and the flag kept."
    source := "setobject.c:3097-3123, :600-609, :1410-1428; Python/gc.c:2132-2138; difftest dictset_set315_diff.py (s5_fadd: PyFrozenSet_New(NULL) then PySet_Add per key through ctypes.pythonapi, with gc.is_tracked of the frozenset after each call)", status := .proven
    prop := ``SetAddCapi315Body, thm := some ``setAddCapi315Body_proven
    notes := "The refcount-1 frozenset is reached through ctypes with a raw pointer (a py_object result would hold a second reference). A frozenset subclass instance from PyObject_CallNoArgs is tracked already by make_new_set (:1379-1386), so the PyFrozenSet_CheckExact test is pinned by the theorem, not observable through this route. Wrong functions rejected on 3.15.2 (probe and difftest): (1) never tracking: PyFrozenSet_New(NULL) then PySet_Add(f, C()) leaves gc.is_tracked(f) True; (2) always tracking: PySet_Add(f, 's'), (1, 2) or 5 leaves it False; (3) tracking only after a successful add: PySet_Add(f, [1]) raises TypeError \"cannot use 'list' as a set element (unhashable type: 'list')\" and leaves f tracked and empty, as does a key whose __hash__ raises; (4) testing _PyObject_GC_MAY_BE_TRACKED instead of PyObject_GC_IsTracked: an untracked exact frozenset key (a GC type) leaves f untracked (difftest pool kind fz); (5) a frozenset with another reference: SystemError 'bad argument to internal function', f unchanged and untracked; (6) the set branch tracking: a set from PySet_New stays tracked either way (its flag is not touched)." },
  { id := "set-update-body", pyFile := "Objects/setobject.c",
    pyFns := ["set_update_dict_lock_held", "set_update_lock_held", "set_update_local", "set_update_internal", "set_update_impl"]
    statement := "For every key protocol, argument and script: a set (or subclass) is set_merge_lock_held over its table, set_update_internal's own Py_Is test giving what the merge's does; an exact dict or frozendict gets one resize to (used + len) * 2 when (fill + len) * 5 >= mask * 3, its failure the result, then set_add_entry of each stored (key, hash) of its walk with no __hash__ call, the first failure the result; anything else set_update_iterable_lock_held; set.update(*others) each in order, the first failure the result."
    source := "setobject.c:1186-1340; dictset_diff.py (supd), difftest dictset_set315_diff.py (c_supd, s5_init, fz ops for frozendict operands)", status := .proven
    prop := ``SetUpdateBody, thm := some ``setUpdateBody_proven
    notes := "Wrong functions rejected on 3.15.2: (1) calling __hash__ on dict keys: set().update({H(1): 1, H(2): 2}) makes no __hash__ call (probe, a counting __hash__); (2) refusing a frozendict or taking its values: {3}.union(frozendict({1: 2})) is {1, 3} (probe); (3) no up-front resize: the digest's __sizeof__ after s.update(dict) agrees only with the one resize." },
  { id := "dictset-set-iteration", pyFile := "Objects/setobject.c"
    pyFns := ["setiter_len", "setiter_iternext", "set_iter"]
    statement := "iter(s) gives an iterator at position 0 with the set's size as length hint; next, from any position (one past the table too), gives the first active entry at or after it, moves past it and counts the hint down; at the end it lets the set go, and gives nothing from then on; if the size of the set is no longer that at the start: RuntimeError 'Set changed size during iteration' at this and every later call, even when the size is the old one again. The hint is 0 when the set was let go or its size changed."
    source := "setobject.c:1058-1065, :1095-1136, :1172-1184", status := .proven
    prop := ``Mend.SetIteration, thm := some ``Mend.setIteration_proven
    notes := "DictSet/MendSet.lean. Wrong functions refuted there: a hint of 0, a hint that stays the whole size, an iterator that starts with hint 0, a RuntimeError that does not stick, the set kept at the end, no count. Limit: one thread." }
]

end PyLean.DictSet
