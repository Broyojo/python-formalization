# revZC: 37 rows, 37 FAITHFUL, 0 HOLLOW

## The length of list(x), [a, *x] and f(a, *x)
- Right in all eight rows. Objects/listobject.c (list_extend_iter_lock_held): iter(x), then PyObject_LengthHint(x), then the members. Runs on 3.15.2: list(x), [a, *x, b], f(a, *x) and functools.partial(f, *x) log "iter len"; tuple(x), set(x), f(*x) and f(*x, **k) log "iter" only.
- A ValueError, OverflowError or StopIteration of the length goes on before the first member; a TypeError is passed over.
- Exact list, tuple, dict, set, and the views of a dict take fast paths and are not asked. Mirrors: values and dicts are not asked either.
- No further place of this kind in the bodies of these eight rows. One in another row, outside this task: rebuild_as_list (managers.py:54, entry mpmanagers-pickle) has list(obj), and its English does not speak of the length. I did not read its mirror.

## Missing limits (notes, no verdict hangs on them)
- csFrame "the number is not used": a length that no memory can hold (2**60) is a MemoryError on 3.15.2, before the first member.
- csFrame "An object that has a __length_hint__() and no __len__() is outside": one whose len() raises a TypeError is asked for __length_hint__() too (run: "iter len hint").
- csFrame lists what has no handled exception in the log (attribute, operator, item, ...): iter() and len() of args in the fallback call of serve_client() belong in this list.
- sgnFrame: "objects that have no __eq__() and no __hash__() of their own": real members of Signals have those of int. No harm, since _signal gives distinct ints, but the sentence should name them.
- signal.py: pthread_sigmask, sigpending, sigwait and valid_signals exist only where _signal has them; no entry says so. Nor does one say which function of _signal gives each its __doc__ (the decorator lines); only _wraps itself has a law.
- Difftest: the objects of textlibs_mpreduction.py raise only TypeError from len(), so the path "another exception goes on" is not generated there for _rebuild_partial. My run shows that it holds.

## Possible CPython bugs
- unctrl(0xff) is '!^\x9f' (record textlibs-curses-ascii-unctrl-meta-delete): law, English and refutation are in step with it, also for -1 ('!^\x9f') and 0x17f ('^\x9f', no '!'). main, read today, still begins with `if bits == 0x7f`.
- On main, ctrl() and alt() have other bodies than 3.15.2 (ctrl() leaves a character outside ASCII as it is). Not a matter for these rows.

## Not checked
- No build, audit or difftest was run. That the theorems compile is taken from the author.
- The frames' base definitions (Law, Caught, Behind, For, ordM's comparison of floats) were read only where a row turns on them.
- Namespace.__repr__ with an object as __dict__ was not run (my script failed on it); judged from list(x) and the source.
- The parts of the last eight rows that the diff does not touch were compared with the source, not judged anew in every limit.
