# Review GA: proxy of f_locals (29 rows), getargs (4), structmember (1): 34 FAITHFUL, 0 HOLLOW

## HOLLOW
None. I found no wrong mirror, no law that is false in scope, no plausible wrong function that a law admits, and no false sentence about an ordinary input.

## Re-reviewed rows: the named defects are gone
- converttuple, convertitem: w* is now the named exception; PyErr_Clear() stands only at getargs.c:1359 in convertsimple(), so the sentence is complete.
- vgetargskeywords_impl: 20 calls run on 3.15.2 ('||i', '$$i', '$|i', '|$|i', '|i|i', '$i$i', '$i|i', '|i$i|' and others); each agrees with the new text.
- parse_format: read, not run by itself; skipitem() leaves the place on a failure, so "impossible<bad format char>: '|i'" is right.
- PyMember_GetOne: `reads` has the right size for each type number; frame and difftest (last bytes of the object) follow it; get_wrong24 and 25 refute the old gap.

## Limits of framelocals-*
- Second assignment to a free variable whose place frame.clear() emptied: named, not ordinary; the first assignment and reads are inside. Allowed.
- Code in a call that clears, ends or closes the frame: named, exotic. Allowed (see the known crash below).
- Exclusions of dealloc, tp_clear, visit: allowed by AGENTS.md.

## Small wording (no verdict)
- framelocals-methods writes p.get(key, default=None) and p.setdefault(key, default=None): both take no keywords
  (`p.get('a', default=1)` is TypeError 'FrameLocalsProxy.get() takes no keyword arguments', run). Write `/` behind them.
- frame: "the hidden ones of an inlined comprehension" can be read as every comprehension. In a function the variable of a comprehension is plain:
  p['i'] = 77 within it sets it (run). Hidden ones occur in a module or class body, where f_locals is a proxy only while one has a value. Say so.
- framelocals-object does not say that a frozendict counts as another object (p == frozendict(p) is False, p | frozendict() a TypeError; run). The law has it.
- update() without an argument or with keywords is refused by the caller, not by this function; not told.

## Bug records
- corelibs-framelocals-merge-exception: true, REPRODUCED on 3.15.2; known as gh-153418, its PR gh-153421 open and not merged; same code on today's main.
  Also reported in the list of gh-146102. `p |= d` as a statement gives the SystemError by way of the fallback to the slot of `|`.
- corelibs-framelocals-or-left-operand: true, REPRODUCED on 3.15.2; same code on today's main. 9 searches and the texts and comments of
  gh-125731, 136308, 146102, 153418, 157869 show no duplicate. New, as it says; P4 is fair. The search "FrameLocalsProxy" now gives more than 20 results.
  Neither open PR (153421, 159993) changes the check of the left operand.

## Other CPython problems
- framelocalsproxy_setitem() takes the pointer to the fast locals before it calls hash() and ==, which is a memory-safety problem when that code closes the
  frame: known, gh-162593 (open). Could be named beside the limit in the frame.
- The author's limit on a free variable emptied by frame.clear() looks like a memory-safety problem too; I did not develop it.

## Least sure
- framelocalsproxy_setitem: the largest body; the theorems of one answer assume no free variable (Sound.free), so free places rest on the law itself and setitem_wrong10.
- vgetargskeywords_impl: a very long statement; only the changed sentences were run.

## Not checked
lake, lean, Audit and the difftests were not run. Proofs were read only in part; Use.lean was not read. Main was read, not run.
Memory failures, free-threaded branches and tier 2 were read only. The unchanged sentences of the getargs entries were compared with C only in part, by reading.
