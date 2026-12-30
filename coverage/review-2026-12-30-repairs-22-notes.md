# Review revBU: 31 mended rows, and the counted rows on changed helpers

HOLLOW 2 of 31, both on inputs that hardly occur, by the rule "left out silently is a defect":
- sax-escape, quoteattr. Add: "A key that is an object in a dict that the last replace gave has no == of its own", and Usual in its law.
- getpass-editor, refresh_display. Add the OverflowError from 2**63 on, or "prev_len and the prompt together fit in memory" with a hypothesis.

## Sentences to add or to correct (no verdict depends on them)
- xmlrpc-request-handler: add "a float is known by its bits, so two nan objects with the same bits are not told apart". Now "a nan is in a list as the same object only" says more than the law does.
- xmlrpc-request-handler: the list of marks still names "rpc_paths that are a dict or bytes" and "a path that is an object in rpc_paths that are a text"; the law models them. Take them out. A path that is a tuple with a list or an object, looked up in a dict, seems to have the mark still: say so.
- getpass-editor: say what comes first for a stream without write and a bad prev_len.

## Narrowed tests
- saxutils: the last replace gives no float. Written in sax-escape. No common case is lost.
- sysconfig: calls inside _extend_dict do not change the dict that is gone through. Written in the frame. The order of == only follows the side on which CPython has the object. No common case is lost.
- xmlrpcserver: floats by bits. Written in a docstring of Xs/Handler.lean, not in the entry (see above). No common case is lost.

## Counted rows on changed helpers: none found wrong
- cmpM, neC, itemOf, inM and lowerM changed towards CPython: floats by value, TypeError of a float as an index, `in` of each container, the final sigma.
- Usual was added to laws in Sc and Pm. It takes away only a key with a hash of a text and an == of its own. Plain subclasses of str and StrEnum stay inside. The frames say it.
- Read: the definitions, the statements and the diff. Judged by reading, not by running the model.

## Run on 3.15.2 (real functions, stand-ins as arguments)
_subst_vars, _extend_dict, _init_posix, parse_config_h, expand_makefile_vars, quoteattr, _qname, the editor's __init__, refresh_display and is_eof, lower() with a sigma. Both HOLLOW cases were seen there. The model was not run; what it gives is read from the Lean text.

## Not checked line by line
- proofs, build, audit, and the instances in the *_wrong theorems
- shared helpers beyond their statements: Fmt, ReprV, pctM, IntE, unpack2, hashAs
- how the difftests write values, and whether they agree now
- webbrowser and platform on the real interpreter; the bodies of _init_config_vars and get_platform in full
- users of cmpM, itemOf and lowerM outside Ft, Im, Xr, Xs, Pm, Sx, Sc, Gw

## Pattern
A mend of the kinds of an argument stops at the kinds: the size of an int and the == of a key inside an answer are missed.

A script t1.py was in this directory for the run on pc and is removed.
