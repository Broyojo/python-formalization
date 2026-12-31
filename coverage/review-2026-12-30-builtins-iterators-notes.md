# Review of Blt (iterators, min/max, sum) and _reduce_partial, 3.15.2

28 rows: 28 FAITHFUL, 0 HOLLOW. Read at the branch next27land, not built.

## Why the laws hold up
- Each law is a two-way statement (`At ... <-> Gives (f ...)`) for any world, state and exception type, so a changed order, argument, text or a dropped failure path fails.
- `SystemError NOT REACHED` cannot come out: the laws cover every length of the argument list.
- Texts, singular and plural, strict checks, state after an error in the middle, sum() fall backs, ties and operand order were run on 3.15.2 (t.py here) and compared by reading: no difference.
- `_reduce_partial`: `{}` is made by newM in the call, also for a false `{}` that was given; true keywords stay the same object; wrong4 (one shared {}) is refuted.

## Excluded rows
- filter/map/zip_dealloc: untrack, drop references, tp_free; no weak references, no finalizer of their own. The exclusion is right under the policy of AGENTS.md.
- filter/map/zip_traverse: Py_VISIT only. The exclusion is right under the same policy.

## Notes, none of them HOLLOW
1. sorted: that the list is new is said in the English and in the comment of the step `toList` only; the answer in Lean is its members. `sorted_` that returns another list with the same members passes. A conjunct needs lists with identity.
2. The name T: tp_name of a C type has its module, `'collections.deque' object is not an iterator`. World.tname is commented as `type(x).__name__`, which is `deque`. The law is not wrong (the name is of the outside); the comment and the frame should say tp_name.
3. World.Kind: the comment names `cplxSub`, which is no constructor. A subclass of complex is `other` and is added by `+`, as in C.
4. cs_add: lo is not fixed for an infinite or NaN operand (written in the notes). No effect on sum(): hi stays infinite or NaN, and SumLaw uses csAdd itself.
5. The frame says that a law tells nothing about a run without an end. It tells more: a function that ends there fails the law.
6. sum() without items and with a start that is an int outside a C long gives start itself; the English names only starts that are not exact int, float or complex. The law has it.
7. A keyword with a lone surrogate is no Lean String; nobody passes one. Could be one word in the frame.
8. zip: that items taken before a short iterator are lost is told; the tuple of the zip object keeps them, which only gc could show.

## CPython
- Known: sum() frees a float of a subclass as an exact float in the complex loop (gh-150868). Main of today has PyFloat_CheckExact there. The entry names it.
- Main also has PyLong_CheckExact in the float and complex loops, so a subclass of int leaves the fast way there. The entry is right for 3.15.2 only.
- filter, map and zip constructors are split into *_impl on main. Nothing new found.

## Not checked
- No build, no Audit, no difftest run; that the proofs compile is taken from the branch.
- Argument Clinic parsing of all, any, aiter, anext and sum (out of scope in the frame).
- _Py_CalculateSuggestions, callable_iterator, anext_awaitable, PySequence_List and list.sort themselves.
- binary64 lemmas (Fast2Sum, PyLong_AsDouble rounding) were read as statements, not reproved.
- Other rows of reduction.py, the Env, In and Run entries, moduleobject.c.
