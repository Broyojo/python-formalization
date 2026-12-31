# Review of Python/hamt.c (80 rows) and three rows of Objects/descrobject.c: 82 FAITHFUL, 1 HOLLOW

## HOLLOW
hamt_node_bitmap_without (hamt-nodes). NLaw.bitmapWithout has the hypothesis `forall n s s', rec n (shift+5) h k s != (.ok .empty, s')`, over ALL nodes n.
For the function that C calls, rec = nodeWithout N m with m > 0 and shift <= 30, it is false for every h and k: take n = bitmap (1 <<< digit h (shift+5)) [(k, v)],
or at shift 30 a collision node with the one pair (k, v); both give .empty. So the field never applies to the real recursion. NodeWrong.lean shows it: the other
refutations use nodeWithout K0 8, those of bitmapWithout need the artificial recW. The notes call it an invariant ("a child does not become empty under a
bitmap node; the deep laws show that they hold in each tree"), which the formal hypothesis is not.
Mend: ask it only of the children, `forall n, .inr n in l -> forall s s', ...` (the proof uses it at this one child), or drop it and give the .empty case its NOT REACHED mark.
Severity: low. The mirror is right, I found no plausible wrong function that passes, and withoutDeep fixes the behaviour of the whole. Whoever counts only wrong functions would pass it.

## The two points
1. Keys that answer inconsistently. The exact laws are equivalences with the mirror; as Lean statements they stay true. About CPython:
   - only `==` changes, hash fixed: from reading, the mirror is still exact (no branch of C depends on an earlier answer), so these laws stay true.
   - `__hash__` changes: the laws can be false. A stored key whose second hash differs from the new one only in bits below the present shift sends both down
     to shift 35; the model says NOT REACHED, C shifts a 32-bit number by 35 (undefined) and goes on.
   The frame leaves both out in writing, and AGENTS.md allows this for a key with an `__eq__` or `__hash__` of its own. No defect. Better: say the limit is needed for the hash
   only, and put the keys with a changing `==` back into the difftest. ContextVar keys are not touched.
2. hamt_node_array_assoc compares child_node with self (:1672). Stated correctly in the English, in onPath/AssocAt and in the notes. Run: with 16 keys set(k, same value) is the same
   object, with 17 a new one, still new after deletion to 16 (array node), the same again at 15. Main today: the same comparison (line 1679). No issue or PR found
   (searches: hamt_node_array_assoc, HAMT, hamt.c, "hamt self child_node", "hamt array node assoc same", "contextvars hamt set same value new object"; PRs: hamt).

## Text and limits to mend (no row turns HOLLOW)
- "Frozen (asking for a hash or == changes no hamt and no iterator, and a new object is another one ...)": the structure says this of hamts only. Nothing in it keeps iterators through
  hash, ==, newTree, pair or putIter of another iterator, and no field says that a new iterator or tuple was not there before.
- Therefore "each pair exactly once" does not follow by repeating the field iternext for an iterator of ITEMS: its end state is behind W.pair, about which Frozen says nothing. Each
  single step is fixed (iternextX). Mend: keep `iter` in Frozen for pair, hash, eq, newTree, and for other iterators in putIter; then state the chain.
- Wf of the empty hamt is proven (empty_wf) but is no field of OLaw; the frame claims it. Add it: it is the start of the induction.
- AssocAt and WithoutAt do not have Asks in the case of success (FindAt has); "asks for no hash but ..." for set and delete follows from AssocX/WithoutX only.
- o[key]: a key that is itself a KeyError instance is raised as it is (run). The English names None and a tuple only; the step setObject leaves it open.
- "an array node, which comes with more than 16 children": it stays with 16 after a deletion.
- NOT REACHED stands also behind the argument checks of set and get and at the bounds of depth; the frame does not list these.
- Line numbers in comments that are off: fold32 421-425 (is 424-425), grow_ 811-841 (815-848), AskW :1002 (1021). Those of the entries are right.
- hamt_alloc: exclusion allowed as allocator plumbing. By "easy functions are formalized" it could be a row: count 0, no root, no weak references.

## property_getter, property_setter, property_deleter and the other changed text
Run on 3.15.2: P(g,None,None,'given').setter(f) calls P(g,f,None,None), doc None, or that of g; the new doc after `p.__doc__ = 'new'` is kept or lost as said. Law and English agree.
The changes in Dsc.lean (mappingproxy slot, twin, descr-access, nested calls) and Fnc.lean (docstring flag, stack level, `__module__`, `__dict__`, `__get__`, refusals) were read against
the C code and descriptor.rst, a part was run; nothing false found. Exotic: `property.__dict__['__doc__'].__set__(p, x)`, which writes to the C field of an instance of a subclass, is not named.

## Possible CPython bugs (nothing filed)
- :1672 should compare with `node`; harmless (one more path of nodes for a pair that is there), and the branch is dead: if it ran, it would return self without a reference of its own.
- FunctionType of a code object with the docstring flag and empty co_consts passes NULL to PyUnicode_Check() (read only, not run; hand-made code objects are not supported).

## Not checked
No build, audit or difftest was run; proofs were read in part, not compiled. tp_clear of an iterator was not run. Other modules that use Hamt or the contextvars rows were not read.
No already modelled row was found wrong; only the text of those touched by the diff was looked at.
