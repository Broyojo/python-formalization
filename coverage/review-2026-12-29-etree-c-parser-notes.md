# Notes, Modules/_elementtree.c, rows from line 2170 on (47 rows)

HOLLOW (2, one defect): `_elementtree_XMLParser_feed_impl`, `expat_parse_large`
- `E.buffer data` gives a list once and `parsePieces` cuts that list. C keeps a view and reads it again for each piece of 2**20 bytes. A buffer that a handler overwrites in place (allowed while it is exported) differs.
- Seen on 3.15.2: bytearray `<r>` + 2**20+100 blanks + `<y/></r>`; the start handler of r writes `<z/>` over `<y/>`: start gets 'z'. The same with a memoryview.
- Mend: read the piece from the state when its turn comes, or add to etc-parser: "No handler changes the buffer given to feed() while it runs." I judge a written limit enough: the case is rare.
- The generator has no document near 2**20 bytes, so the border of a piece is not tested either.

## Limits or words to add
- etc-iters: "in document order" is no conjunct. Turns fix it, but no theorem says that an unchanged tree gives its preorder. Say "turn by turn", or prove it (this would also be a specification further from the body).
- etc-expat: "the same object is given again" needs that `names` gives back what `setNames` stored; no hypothesis or statement says so. Add: "names and setNames are the reading and writing of one dict."
- etc-expat / etc-parser: the `Parser` that handlers get and `XP.names` that __init__ empties are not joined by any statement. Add: "That the handlers see the fields and names of the XMLParser object is a reading, not a part of the laws."
- etc-build: `factories` with setCommentFactory/setPiFactory: the same remark.
- etc-build: add "Objects that the builder works on are alive during a call." C holds borrowed pointers to `this`, `last` and `last_for_tail` while code of the user runs. Possible memory-safety lead, not developed.
- etc-parser, etc-expat: say that code points of a NUL in the text of expat do not occur (strlen, strncat stop there).

## Citations
- etc-search, etc-search-wrong: source `:2352-2375` for create_elementiter is wrong: 2359 and 2362-2387. The model's own docstring is right.
- Base.lean, `Iter`: `:2157-2166` should be 2160-2168.
- The other ranges that I compared are right to one or two lines.

## Inputs that the test avoids
- URIs with `}`, pieces ending in `]`, surrogates with latin-1, calls after a stray letter: the laws take what expat calls and answers as given, so they hold there. makeuniversal for text with several `}` puts one `{` before all; a system id `a}b` gives `{a}b`, seen on 3.15.2.

## The 15 new `excluded` rows
- All fit the policy: 5 of GC traversal, the rest tp_clear, m_clear, dealloc or free functions that only drop references or free memory.
- `element_dealloc` calls FT_CLEAR_WEAKREFS (:704) and is rightly not among them. No other of the 15 calls such a function.
- `dealloc_extra` is also called by __setstate__ (:1113, :1130), not only by clear_extra; the reason still holds.
- `xmlparser_gc_clear` frees the parser of expat: no effect that Python sees.

## Not checked line by line
- Proofs; the bodies of the *Wrong.lean files (I read those of Iter only); Diff.lean (searched only); the laws of etc-make that the builder uses (read, not reviewed).
- module_exec and PyInit__elementtree are `todo` without an entry: not in this review.

## Patterns
- Laws are relations over a heap with a state after each failure; every row has its own conjunct. They follow the order of the body, and helper functions stand in them by name, each with its own law.
- Easy bodies: 13 (create_elementiter, treebuilder_new, treebuilder_done, six methods of TreeBuilder, xmlparser_new, ignore_attribute_error, _check_xmlparser, version getter).
