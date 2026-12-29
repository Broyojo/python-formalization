# revX2: symtable 2, trace 2, _lsprof 6, _pickle 38 rows: 41 FAITHFUL, 7 HOLLOW
## Limits that the English lacks (entry: sentence to add)
- cpickle-memo: "The pickler has a memo, that is, its __init__ has succeeded." (why memo_put is HOLLOW; better a hypothesis w.pub.has = true)
- cpickle-dump: the limit on the half-made pickler stands in the notes, but DumpLaw and DumpMethodLaw hold formally for pub.has = false too. A written limit, so not HOLLOW; put w.pub.has = true into both.
- cpickle-dump: "What the steps get (protocol, fix_imports, file, buffer_callback, the object) is the caller's argument, unchanged; the statement has the steps with their arguments already in them." The names persistent_id, reducer_override and dispatch_table are in the English and in the meaning of the hooks, not in the proposition.
- cpickle-dump: "NAME is tp_name, so '_pickle.Pickler' for the type itself."
- cpickle-attrs: put the OverflowError of an int outside of a C long into the statement, not only the notes. "write is not set when the output stream is set": a failed lookup makes it NULL in C, the model keeps an old one (cannot be reached).
- cpickle-attrs: "for a type with neither __getattribute__ nor __getattr__ of its own", not "with the usual __getattribute__".
- cpickle-memo-proxy, cunpickle-memo-proxy: "A proxy belongs to an object: type(p.memo)() is not covered."
- cunpickle-memo, cunpickle-memo-proxy: "The unpickler has run __init__" (hypothesis Ok; before it there is no array).
- lsprof-timer: Quiet has no conjunct for _pythrow_callback; the English says "the callbacks".
- lsprof-module: "m_size and the traverse, clear and free functions of the definition are not in the statement", and "that the types belong to this module is not said" (the module is no argument of make and add).
## Checked on 3.15.2
- A dispatch_table property that sets the slot and raises: slot empty after __init__ (the law keeps the table). Only the slot was looked at, no dump was run.
- reducer_override by __getattr__ is found and called; persistent_id is asked for the dumped object itself.
- p.memo = q.memo is a copy: clearing q leaves p.
## Test
- pickle_cw_diff.py: optionalAttr is not run; the lookup of dispatch_table never raises; the generic way of getattr and setattr for other names is not run (stuck in the driver); after memo = q.memo the memo of q is not compared.
- pickle_umemo_diff.py compares all three memos after each step, so it would see sharing.
- No input flag is computed with the source's own expression.
## Leads, not developed
- A pickler whose __init__ failed at its last argument has a file, no memo and a zero buffer size; by the source dump on it is a possible memory-safety problem.
- A proxy made with type(p.memo)() would have no pickler; its methods read it without a check. Only that the type inherits object.__new__ was looked at.
## Not checked line by line
- Proofs; that all entries are proven is taken from the registry, no build or audit was run.
- Wrong.lean of Pickle/CW: read from memory table and proxies on in part; the bodies of the wrong functions of buffer, dump and __init__ were taken from the English.
- trace-write: only the changed clause (makedirs) and the list of definitions; the rest rests on the review before. trace.py's Trace.results, symtable's other rows: not mine.
- Reads, Stop and flush of _lsprof (their own rows); cutUtf8; the generators of the lsprof, symtable and trace tests.
## Patterns
- Values in place of addresses: a copy and a shared object are the same in the model (3 rows). The same defect was mended in trace.py with a flag.
- A flag that the body computes, or a constant argument that it chooses, disappears in a parameter (optional_attr, dump).
- An out-parameter that a failed call sets to NULL is easy to miss (dispatch_table, write).
