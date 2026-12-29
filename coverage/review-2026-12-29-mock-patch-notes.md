# revAX: 21 rows of Lib/unittest/mock.py (_patch, patch, create_autospec, mock_open)

11 FAITHFUL, 10 HOLLOW. Interpreter checks on 3.15.2 (pc, stdin script, no temporary files).

## Sentences to add
- unittest-mock-patch-wrap: "TEST_PREFIX is None, a bool, an int, a text, a list, a dict or a tuple of these" (or state the outcome for bytes and for a str subclass).
- unittest-mock-patch-run: "self.attribute is a text, None, a bool or an int"; that __dict__ of the target is an object asked by [], if the dict case is not mended. A mended model is better: a dict without the name is the usual case.
- unittest-mock-autospec: "entry is a text"; "__mro__ is read to its end before the first class is asked".
- unittest-mock-open: "behind an exception a generator is closed, and a further next() is StopIteration; this is not stated".
- unittest-mock-patch-wrap: "that the cell `patched` of the new function is the answer of wraps(func)(...) is not said": the value holds self and func only, and PaInnerL takes any `patched`.
- unittest-mock-patch-wrap: "a StopIteration of func that __exit__ of a patch raises again as the same object comes out as it is" (run on 3.15.2 for the sync function; the async text was only read).

## Citations
- patch-make: 1688-1712 stops before the body of _patch_object (1715-1723); 1775-1850 stops before `return _patch(` of patch (1851-1854). Same in the headings of Ut/Patch.lean (:1688-1850).
- patch-run: 1462-1682 leaves out line 1684, the last return of stop; same in Ut/PatchEnter.lean (:1669-1682).
- textlibs-mock-patch-class-static concerns decorate_class; the notes of patch-wrap do not name it.

## Checks of my own
- _must_skip with None, 5, True and "x" as spec, five names, both is_type: agrees with the body as mirrored. The limit about the difftest is harmless.
- b'm', 1.5 and (1,) as attribute: CPython names 'bytes', 'float', 'tuple'. Statement: 'list'.
- TEST_PREFIX b'test', 1.5, (b't',): TypeError with the type name; str subclass: works. Statement: NOT THE SHAPE.
- mock_open: reset_data and _read_side_effect hold the same _state list; two open() calls read the same data.

## Patterns
- typeName gives 'list' for every object known by identity and for tuples. The difftest feeds a class whose __name__ is "list" (Listed), so 100% agreement does not test the type name. Other entries that use badNameX, kindName or KindX need the same look; _patch_dict.decorate_class (:1928, reviewed FAITHFUL) uses the same EdgeAt.
- getItem on a dict value without the key is badShape, not KeyError; other users of GetItem need a look.
- A closure as [name, cells] is only sound with a law for its call. `patched` has one, the two lambdas have none.

## Not checked line by line
- Proofs of the ..._iff theorems and of the wrong functions (read as statements); Obeys and the final theorems were read.
- edge, unicodeRepr, numT, notAwaitable and unpackX (shared, used by reviewed entries).
- The harness textlibs_pdbout.py; no difftest or Lean was run.
