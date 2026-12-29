# Review W: 34 rows of Modules/_pickle.c (cpickle-atoms, -containers, -sets, -save, -global): 21 FAITHFUL, 13 HOLLOW

## False statements (probed on 3.15.2)
- cpickle-global, `Named`: a name that is no str gives `must be str, not %T` (pycore_unicodeobject.h:101): full name, not cut. The law and SaveGlobal.lean say tp_name cut to 100 bytes. The note "in the law, not in the test" hid it.
- cpickle-global, cpickle-save: `repr` is a total String. A __repr__ that raises gives its own exception in check_dotted_path, whichmodule, save_global (a str subclass as name, not ASCII) and save_reduce (a `__class__` that answers an object).
- cpickle-containers, English: "one whose size changed raises RuntimeError" is false for one item (the C code returns after APPEND or SETITEM, no check). Its notes claim "a dict of one or two pairs"; only two pairs have a conjunct.

## Mending by kind
- Sizes (3 rows): the conjuncts cover only shrinking; `<` in place of `!=` passes. State the outcome of a batch for any list, dict, set: size at its end not the first one -> RuntimeError.
- Note texts (5 rows, and the 3 above): put `noteText` of Diff.lean, or its literal strings, into the laws.
- repr (3 rows): one limit sentence or a fallible `repr`; save_global needs the text of the TypeError as well, get_dotted_path a failure conjunct.

## Sentences that the English lacks
- cpickle-global, cpickle-save: "repr() and str() of the objects, names and exceptions in a message do not raise and change nothing."
- cpickle-global: "ValueError of the import becomes PicklingError too." "The first exception is kept as __context__; that is not stated."
- cpickle-containers, cpickle-sets: "Saving an item does not move the iterator, and what the iterator gives does not change while it is used." (hypotheses Feeds, Keeps)
- cpickle-containers: "A repr of a key that raises replaces the exception." "The list or dict that is given to the batch functions is not an argument in the law of save_list and save_dict."
- cpickle-containers: "Items that are replaced by others while the size stays are not covered."
- cpickle-sets: the note text of an element is in the English, not in the proposition.
- cpickle-atoms: "The text and 'latin1' of the call of _codecs.encode are named by a constructor; pickle-dumps-twins-norec has the bytes." (add save_bytes to its pyFns)
- cpickle-save: "The NULL object of save_reduce is left out; no caller gives it."
- SaveLaw.lean, docstring of ListExactLaw: "whenever it returns, the size is the first one" has no conjunct.

## Difftest
- Not run: a subclass of type (Kind.metaclass), __reduce__ without __reduce_ex__, "Can't pickle %T object", __name__ without __qualname__, a non-str name, a __class__ of its own, sizes from 2**32 on.
- The narrowed huge items leave lists and iterators of 999 to 2002 and dicts and sets of 999 to 1002 items, so no batch law rests on nothing. Growth while saving is generated (append, dset), so the mirror is tested there; only the law is weak.
- The repr of floats, str and bytes comes from Python's repr(); written as a limit for floats only.

## Not checked line by line
- The proofs, the interpreters in Diff.lean past what these rows use, the `-wrong` proofs, and the laws of memo_put, _Pickler_write_bytes and the buffer (other reviewer).
