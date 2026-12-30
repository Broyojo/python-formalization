# Review of heap.py (17), sharedctypes.py (22), process.py (1): 36 FAITHFUL, 4 HOLLOW

## HOLLOW: SynchronizedArray.__getitem__, __setitem__, __getslice__, __setslice__ (mpctypes-array)
- The entry says "a true answer of it drops the exception, where the answer is None then". The law says the opposite. `withL`/`WithL` (lean/PyLean/TextLibs/Cp/Base.lean:92-100) asks "with end" and then always raises the exception again; its own comment says that the answer is not looked at.
- Input: a = synchronized((c_int*3)(1,2,3), L()), where L().__exit__() returns True (or 1). On 3.15.2: a[9], a[9] = 1, a.__getslice__("x", None) and a.__setslice__(0, 2, 5) all give None. The law gives IndexError, IndexError, TypeError, ValueError.
- The difftest cannot see it: `Me` takes __exit__ from Lock in textlibs_mputil.py:115, which answers only None or False.
- Mend: a WithL that takes the truth of the answer (as withA/WithA, Cn/Sock.lean:12-20, and RunnerRun.lean:216-222 do), a true answer in the difftest, and a wrong function that ignores it. Or: delete the sentence and say that a true answer is outside, as the entry in Cs/Entries.lean does.
- A lock of multiprocessing or threading answers None, so normal use is not affected; the fault is that the entry claims what its law denies.

## Dropped from the test, and the low rate of successes
- A text as an array: named in ctFrame ("no text and no bytes"). Allowed.
- Bytes as the wrapped object: named for SynchronizedArray. A tuple is not named in ctFrame, but utFrame makes an attribute, item or length of a tuple a call of the outside, and repr() of a wrapped tuple, bytes, list and dict on 3.15.2 is what StrA is meant to give. Such objects never come from ctypes. A note, not HOLLOW; one sentence in ctFrame would do.
- 35% successes for Value, Array, heapWrapView: no limit hides in it; the failures are errors of the outside. More successes would make the test stronger.

## Missing or loose limits (notes)
- haFrame: "malloc() and free() keep it so: that is proved" is proved only for calls that succeed (Fresh, a block in use that is not pending). For a failing Arena() or a float the exact law MallocAt holds, but no theorem says that the tables still fit. free() under a held lock keeps Inv trivially, without a theorem.
- rebuild_ctype(type_, wrapper, length): a length that is no int, for a type_ that is no object, is NOT THE SHAPE and is not named. No caller does this.
- make_property: that the cached value is the property whose functions are propGet and propSet is said in the notes and tested, not a part of the law.

## Possible CPython bugs (heap.py and sharedctypes.py on main today are the same files as in 3.15.2)
- synchronized() of a structure class that inherits fields: only cls._fields_ of the class itself gets properties. class P1: a; class P2(P1): b. synchronized(P2(1,2)).a does not exist, while .get_obj().a does. Seen on 3.15.2. No search for duplicates done.
- A field with the name "acquire" or "release": RecursionError, since the property hides the bound method (seen with "release"). The author's record has a query for it but no record.

## Confirmed on 3.15.2
- StopIteration of iter(_identity) goes on; of str(member) it is a RuntimeError. 35 keywords, one SyntaxError text; soft keywords work.
- %r with a tuple, a list, a dict as the lock; the order of reads in __repr__.

## Not checked
- No build, no Lean, no difftest was run: that the proofs compile is taken from the author.
- Shared helpers (V, L, World, repA, F64, listL, namesM) were read only where these rows need them.
- The Windows Arena, macOS, free-threaded builds, and other rows of process.py.
