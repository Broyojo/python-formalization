# Review of Lib/multiprocessing/shared_memory.py: 23 FAITHFUL, 6 HOLLOW

All inputs below were run on python3 3.15.2 (pc) unless marked "read".

## HOLLOW
1. ShareableList.__init__: `ShareableList(x for x in ())` is an empty list. No conjunct covers `.many [] true none`: `made` and `GivesBack` have once = false, `once` has l != []. The statement says only "n > 0".
   Mend: I mk (.many [] true none) nm = I mk (.many [] false none) nm.
   Also: Inits.single uses kindName, which is "object" for every .obj, so the text is wrong for `ShareableList(range)` ('type' object is not iterable). Take the (cut) name as data, or limit it in smFrame; whFrame has that limit, but the list entries do not include whFrame.
2. _get_back_transform: `l._get_back_transform(0)("ab")` for a str or bytes item is TypeError("rstrip arg must be None or str"). GetsBack.wrong (hypothesis bytesIn v = none) gives AttributeError "'str' object has no attribute 'rstrip'". The generator has `"ab"[:0] or b"\0a"`, which is always bytes, so the difftest cannot see it.
   A bytearray has rstrip() too: the answer is 'a' (key 1) or bytearray(b'a') (key 2), and the law gives AttributeError.
   Mend backTo and add a conjunct for each, and give the test a text and a bytearray.
3. __getitem__ and 4. __setitem__: a position whose class name has 150 letters: the message has 100 of them. noOrderX does not cut. Mend: cut100 in noOrderX, or state that k is the cut name; add a long name to key() in the test.
5. index: `l = ShareableList([]); l.shm.close(); l.index(1)` is ValueError("ShareableList.index(x): x not in list"). 6. format: '' for the same list.
   The statement of mpshlist-all says TypeError behind close() "but for an empty list count() gives 0 and repr(l) works". Mend: a conjunct for n = 0 in Finds and Formats, and the sentence.

## The two refuted laws
Both are right, and so are the mechanisms and observed values in the two YAML files (read; not re-run). In negative-index the quoted sentence begins "Provide a mutable", not "Provides" (Doc :288).

## Narrowed tests
- Steps stop behind a write below -n: allowed, smFrame leaves these positions out in writing. Same for positions where foreign bytes are read as a format.
- Steps stop behind a direct format change: allowed, the law says what the format and key are, and the item is then of another format.
- Foreign item count capped: allowed, named (MemoryError). nan by its bits: allowed, named.
- Not named anywhere: no text for a back transform (point 2).

## Missing limits and citations (notes)
- Closed list and a position out of range: l[7] is IndexError, not TypeError; no conjunct, and the statement does not say which wins.
- Layouts asks for an open block. The six bodies use _list_len only and run in __init__ before the block exists; `len(self)` in its place would pass. Better: for every l with l.len = n, open or closed.
- count(IntEnum member) counts as its int: say so; the frame lists "one of the six types".
- _get_packing_format below -2n - 1 and _set_packing_format_and_transform below 0 are not described.
- _back_transforms_mapping is :287-292, not :281-286 (entry mpshlist-get and List.lean). store() is :343-369, not :341-367. In Block.lean sizeFd is :113-117 and mapFd :115-117.

## Possible CPython bug, main only (3.15.2 is not affected)
On main of today a place is 8 * ((len(encoded) - 1) // 8 + 1), so 0 bytes for "" and b"". With main's file run on 3.15.2: l = ShareableList(["", 7, 8]); l[0] = 5; list(l) is [5, 5, 8]. The write goes over the next item. Three searches (ShareableList with empty string, zero length, empty) found no issue.
main also closes and unlinks the block when packing fails (gh-161098), and __del__ only closes the descriptor there.

## Not checked
No Lean build, audit or difftest was run; proofs were read, not checked. The shared base (L, World, cmpP, FmtA, RepW, plusM, utf8Decode, reprF) was only looked up in part. Windows branch: outside by the frame. Duplicate queries of the two YAML files were not repeated. No row of this file is counted as modelled yet.
