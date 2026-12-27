# Checks for the typing unbounded tuple fix

Date: 2026-12-27. Bug record: `bugs/corelibs-typing-unbounded-tuple-after-argument.yaml`.

## The fix

One line of `Lib/typing.py`: `plen - right - left - typevartuple_index - 1` becomes `plen - right - typevartuple_index - 1`.

- With no argument before the unbounded tuple, `left` is 0, so nothing changes.
- If each parameter after the `TypeVarTuple` has its own argument, the old count is negative and the new one is 0. Both add nothing.
- Without an unbounded tuple, `right` is all parameters after the `TypeVarTuple`, so the new count is 0.
- The reproducer fails on 3.14.4, 3.15.2 and main.

## Tests

Linux x86_64, existing main build (3.16.0a2+dev). Nothing was built: the patched `typing.py` was put first on `PYTHONPATH`, and the imported path was checked.

- 12 forms for generics, `tuple` and `Tuple` with one or two parameters on each side: 8 raised TypeError before, all
  are right after.
- `test.test_typing` as it is, with the fix: 743 tests, OK.
- `test_typing.py` with the new lines, under another file name: an unpatched copy of `typing.py` gives 6 errors, all of
  them the new case `[str, *tuple[int, ...]]` for the three kinds of alias and both spellings of tuple. With the fix: 742 tests, OK.
- The other two new lines pass before and after; they guard the forms next to it.
- Not run: the full test suite.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

TypeVarTuple too few arguments; TypeVarTuple unbounded tuple; _typevartuple_prepare_subst; TypeVarTuple substitution
arbitrary-length tuple; typing unpacked tuple TypeError too few arguments; PEP 646 subscript unpacked tuple generic.
**No duplicate found.** Related:

- PR 155646 (open, gh-140596): changes the default of a `TypeVarTuple` in the same function, a few lines above. Not this
  bug. Whichever is merged second may need a rebase.
- gh-91162 (closed): the design of the substitution.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
