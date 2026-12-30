# Checks for the inherited fields fix

Date: 2026-12-30. Found while modelling `Lib/multiprocessing/sharedctypes.py` (bugs/textlibs-mpctypes-inherited-fields.yaml). `fix.diff` is against
main 5a2479894d. File it when no other multiprocessing PR of ours is open.

## Tests

Linux x86_64. Nothing was built: sharedctypes.py of the day and the new test were put over the `multiprocessing` and `test` packages of the existing
main build (2026-10-29), first on `PYTHONPATH`, with `-X frozen_modules=off`.

- The Value, Array and sharedctypes tests of test_multiprocessing_fork and _spawn: 13 each, all pass with the fix. With the unfixed module of that
  build only the new test fails.
- The reproducer gives the same wrong output on 3.14 and 3.15.2, and on the unfixed main build.
- Not run: a checkout, Windows, macOS, the full test suite.

## To know

- `cls._fields_` is still read first, so that a type without fields (a pointer, for example) raises the same AttributeError as before.
- Not part of this: fields of an anonymous member (`_anonymous_`) have no property either, and a field with the name `acquire` or `release` gives a
  RecursionError (bugs/textlibs-mpctypes-field-name-clash.yaml).

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

multiprocessing Value Structure inherited fields; sharedctypes synchronized base structure; sharedctypes _fields_; synchronized Structure subclass
attribute; multiprocessing Value ctypes structure inheritance; sharedctypes class_cache. **No duplicate found.**
