# Checks for the singledispatch MRO fix

Date: 2026-12-27. Bug record: `bugs/corelibs-singledispatch-mro-split.yaml`.

**The fix is safe but partial.** It covers every call where no implicit (registered or inferred) ABC is
involved. The fix suggested in the record covers more, but breaks calls that work now, so it is not used.

## Choice of the fix

"Implicit ABC": a type in the registry that is not in `cls.__mro__`, but `issubclass(cls, it)` is true.

1. **Record's suggestion: pass `list(cls.__bases__)` to `_c3_merge` as one more sequence.** Not clearly safe.
   An implicit ABC may list the same bases in another order. The merge has no solution then:

   ```python
   T = typing.TypeVar('T')
   class I(abc.ABC): pass
   class A(typing.Generic[T], I): pass
   class C(I, typing.Generic[T]): pass
   A.register(C)
   f.register(A, ...); f(C())    # works today; RuntimeError: Inconsistent hierarchy
   ```

   The present code already raises this error if both conflicting bases are in the part up to the last ABC.
   Replacing the two partial lists by the full list (instead of adding it) gives identical results.
2. **The same, but retry without it when the merge fails.** Fewer new errors when retried at each level; none
   seen when the whole computation is retried. More code, and two passes.
3. **`if not abcs: return list(cls.__mro__)` in `_c3_mro`.** Makes its docstring true, but `_c3_mro` is recursive,
   and the changed order of a base can still conflict with an ABC inserted further down: a few new errors.
4. **Return `cls.__mro__` from `_compose_mro` when there are no implicit ABCs (chosen).** With nothing to insert,
   the first registered class in `cls.__mro__` wins, which is what the docs say. It cannot raise.

## Old and new results on random hierarchies

698,649 dispatches (6 seeds, 6,000 hierarchies each; 4 to 9 classes, plain or ABCMeta, up to 4 bases, random
`register()` calls, random `__len__`/`__iter__`/`__contains__`/`__hash__`/`__call__`, random registries including ABCs of
`collections.abc`). The class itself is never in the registry, as `dispatch()` looks there first. These hierarchies
are far more tangled than real code; the counts only compare the options.

| Change from old to new | 1 | 2, each level | 2, whole | 3 | 4 (chosen) |
|---|---|---|---|---|---|
| same implementation, other internal order | 1911 | 1933 | 1911 | 1149 | 928 |
| real base -> another real base | 153 | 153 | 153 | 111 | 111 |
| implicit ABC -> real base | 14 | 14 | 14 | 1 | 0 |
| real base -> implicit ABC | 6 | 6 | 6 | 0 | 0 |
| implicit ABC -> "Ambiguous dispatch" | 2 | 2 | 2 | 0 | 0 |
| "Ambiguous dispatch" -> real base | 4 | 4 | 4 | 0 | 0 |
| **worked -> "Inconsistent hierarchy"** | **1271** | **56** | **0** | **41** | **0** |
| "Ambiguous" -> "Inconsistent hierarchy" | 68 | 7 | 0 | 5 | 0 |
| "Inconsistent hierarchy" -> no longer that error | 14 | 14 | 14 | 14 | 3 |

A real base chosen that is not the first registered one in `cls.__mro__`: 420 before, 309 with option 4,
265 with option 2, 77 with option 1 (which raises in many of the others).

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

| Query | Results |
|---|---|
| singledispatch mro order | #105883, #62444, #52044 |
| _c3_mro | #144133 (DoS list), #62444 |
| _c3_merge | #67760, #136844 |
| _compose_mro | #117097, #90190, #72526, #62444 |
| singledispatch linearization | #62444 |
| singledispatch ABC wrong implementation | #62444, #68588, others unrelated |
| singledispatch multiple inheritance | #65966, #62444, #78986, #31841 |
| singledispatch Inconsistent hierarchy | #67760 (falsy metaclass, fixed), #70935, #62444 |
| functools C3 mro bases | #136844, #62444 |
| singledispatch in:title (open) | #162717, #162703, #110373, #68785, #143886, #101602, #117097, #84644, #91186 |

**No duplicate found.** gh-62444 is the change that added the C3 code. gh-162703 / PR 162717 (open) is about the
dispatch cache and `register()` with unions; it also changes `functools.py` and `test_functools.py`.

## Tests

Linux x86_64, existing main build c76d734c1d (2026-12-05, 3.16.0a2+dev). Nothing was built: a copy of `Lib` with the
patched files was put first on `PYTHONPATH`, with `PYTHON_FROZEN_MODULES=off`.

- The issue example prints `Base` on 3.14.4, 3.15.2 and main, and `Interface` with the fix.
- New test on the unpatched `functools.py`: fails, `AssertionError: 'Base' != 'Interface'`.
- With this fix and the linecache one together: `-m test test_functools test_linecache test_traceback test_tokenize`:
  SUCCESS, 980 run, 2 skipped (973 before).
- test_typing, test_collections, test_dataclasses, test_pprint: pass.
- `git apply --check` is clean on ef1fce0 (`vendor/cpython-main`) and on main of today (70b1dbcd5e).

The directory on the test machine was deleted; no processes were left running.

## Questions a reviewer might ask

- *Why not fix `_c3_mro`?* See options 1 and 3. Its docstring ("works exactly like the built-in C3 linearization"
  without *abcs*) stays inaccurate for direct calls, which only the tests make.
- *What if an implicit ABC is registered too?* The old order remains. In the issue example, also registering
  `collections.abc.Hashable` brings back `Base`. The PR text says so. If reviewers want this fixed, option 2
  (whole) is the one that added no "Inconsistent hierarchy" errors above.
- *Compatibility?* Code that relies on the wrong choice gets another implementation. Whether to backport is up to
  the maintainers.
- *Metaclass with its own `mro()`?* The real `__mro__` is now used when there are no implicit ABCs.
