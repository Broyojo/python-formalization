# Review of Python/hashtable.c (CPython 3.15.2), 20 rows: 19 FAITHFUL, 1 HOLLOW

## HOLLOW
- `_Py_hashtable_foreach` (:268-283, ctable-get). C calls `func(ht, entry->key, entry->value, user_data)` (:275).
  `foreach_`, `Each` and `Fns.foreach` have `f : K -> V -> S -> Int x S`: ht and user_data are not there, the
  English says "calls func for the key and the value", and no limit says that the two are left out.
  - Wrong function that passes: `func(ht, entry->key, entry->value, NULL)`; it cannot even be told apart in the model.
  - Input: keys 16 and 32, foreach(t, cb, 777). Real 3.15.2 calls cb(t, 16, 17, 777), cb(t, 32, 33, 777).
    tracemalloc.c:1111, 1151, 1191, 1215, 1334 depend on user_data.
  - The difftest does not see it: it passes None as user_data, and `each` does not note t or u.
  - Mend: a type U, `f : Tab -> K -> V -> U -> S -> Int x S` (or a token for the table), `foreach t f u s`, the law with
    `f t e.key e.val u`, one wrong function that drops u, and a user_data in the test that `each` writes to the log.

## Notes, no row fails on them
- new_full, English: "the five functions" are four functions and the allocator (a pair of malloc and free).
- new_full copies `*allocator` (:335); the English does not say that a later change of the caller's struct is not seen.
- Limits: that `buckets` has nbuckets lists, and nentries is the number of entries in them, is used but not written.
  foreach, clear and destroy walk `t.buckets` in the model and 0 .. nbuckets - 1 in C; the same with this invariant.
- get and steal give `none` for "not found" and `some v` for a value; C has one NULL for `none` and for a value NULL.
  The English of get says it, that of steal does not.
- While clear runs, buckets[i] still points to entries that are given back, besides the old nentries that the note names.
- hashtable_rehash: new_size * 8 is not reduced modulo 2^64 in the model; with nentries below 2^53 it cannot wrap.
- The law does not say that the generic search and the one for addresses agree in a table with both address functions.
- Limits of the author that are in the frame: callbacks do not change the table, NDEBUG, nentries below 2^53, nbuckets a
  power of two from 16 on. round_size above 2^63 is in the entry and the law. I find them allowed by the scope rule.

## Possible CPython bugs
- None in behaviour. pycore_hashtable.h:81 says "Comparison using memcmp()" for _Py_hashtable_compare_direct(), which
  compares the two pointers. Python/hashtable.c on main is the same file as in 3.15.2 today.

## Run on python3 3.15.2
- foreach as above. The model's grow, f24, low and high, written again in Python, against real float and double
  arithmetic: 200000 random n below 2^53, many at the two limits, no difference.

## Generator
- Reaches growth, shrinking (the 30% that fill and empty), several entries in a bucket, equal hashes with different keys
  (factor 0), answers of the comparison below 0, and refused memory by call number and by size.
- It never gives user_data; `t_destroy_entry` of the shim is bound and never called alone (only through clear and destroy).

## Not checked
- No build, audit or difftest was run; proofs were read by their statements, not line by line.
- Callers were searched with grep and a few callbacks were read, not each one. 32-bit builds are outside the limits.
