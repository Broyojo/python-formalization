# Sentences to add
- modulefinder-import: "m of ensure_fromlist is an object (a Module)" (or mend HasT for None, bool, int, text): the only HOLLOW row.
- modulefinder-import: "a __name__ of the caller that is a float or bytes is outside, too (NOT THE SHAPE)". Now: "an object or a container". Real: AttributeError / TypeError. No real program: Module names are texts.
- modulefinder-code: "when a fromlist of scan_code has an object or a float in it, `'*' in fromlist` is one call of the outside" (flat, Mf/Find.lean:199; only modulefinder-tables says it, for excludes). The compiler gives None or a tuple of texts.
- modulefinder-code: "that the ImportError is being handled (sys.exception()) while msgout is called in load_module is not in the law". Only modulefinder-import says it.
- modulefinder-code: "a what that is a float is outside, too".
- modulefinder-tables: "an excluded name that is an int of more than 4300 digits is outside": the law gives the ValueError of str() at once, CPython raises the ImportError, whose str() raises (run).
- modulefinder-setup, -tables, -import, -code: "the names of parameters by which a caller may give them are not in the law" (only modulefinder-names says it).
- modulefinder-setup: "an attribute that is shown is read twice" holds for __file__ and __path__ only, not for __name__.

# Citations
- modulefinder-setup source: 101-121 should be 100-122 (the last line `return s` is :122).
- modulefinder-code source and Mf/Code.lean:10: the kinds are at :13-19, not :15-22 (_SEARCH_ERROR :13 and _PY_SOURCE :14 are outside of the cited lines).

# The author's limits
- scan_opcodes read to its end; loops read at once: stated. No answer changes in a real run: _find_imports and _find_store_names depend on the immutable code object; a handler that raises ends both in the same way; fromlist and co_consts are lists or tuples that nobody changes.
- sys.exception(): stated for -import, not for load_module (above). ImportError.name: stated in -code.
- names that are objects: stated. float __name__, float or object in a fromlist: above. float in excludes: stated in -tables.

# Checked on 3.15.2 (runs, not the difftest)
- texts of the TypeErrors of determine_parent, find_head_package, load_tail, ensure_fromlist, msg, msgin, msgout, load_module; the slice text without "None" is right.
- a run of a script with json, xml, email.*, relative imports: argument and answer kinds of 13 methods. The law has a computed branch for each; none is NOT THE SHAPE.

# Not checked line by line
- the proofs (..._iff), the Wrong files beyond their statements, wr/look; build, audit and the 100% of the difftest were not run.
- Binary64 comparisons, unicodeRepr, bytesText, numT, PlusV beyond the clauses used here; the generator helpers of textlibs_site.py.
