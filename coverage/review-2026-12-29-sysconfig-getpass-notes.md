# revBQ: sysconfig (30 rows) and getpass (25 rows)

Limits that the English lacks (a sentence mends most HOLLOW rows)
- sysconfig-base, -expand, -schemes, -files, -vars: "a key object with a hash and an == of its own is not compared with the keys of a dict"; the present "an object is asked for ==" is not what sameKey does.
- sysconfig-expand: "a mapping that is no dict, and s as an instance of a subclass of str, are not modelled"; "a field name that begins with a digit" for "a number as its name" (better: mend `placed`, only a name that is all digits is a place); on nt a | that gives no dict.
- sysconfig-files: "a line that is an instance of a subclass of str", "_init_posix of an object".
- sysconfig-vars: "a text with U+03A3 has no lower() here"; the present sentence says the contrary.
- sysconfig-schemes: "what _INSTALL_SCHEMES and _SCHEME_KEYS hold is the state's": no law has the tables of :34-107, the user schemes of :140-172 or the headers of a build.
- sysconfig-files: "_sysconfig.config_vars() gives a dict"; an object mapping is NOT THE SHAPE in updateAt (the C function gives a dict always, so not counted).
- getpass-editor: "ctrl_chars is a dict, None, a number or an object", "prev_len is None or an int".
- getpass-keys: the key object with its own ==, as above.
- getpass-line: a readline() that gives a dict with the key -1 is a KeyError in lastOf (not counted, no file does this).

The three narrowed generators
- sysconfig, an object as index of a text, a number as index of bytes, the system name no text: written in -schemes and -vars; no common case is left out.
- getpass, characters of tcgetattr: written in -ways; bytes and ints for the characters are covered. io.TextIOWrapper gives an object: written, always so.

Patterns
- The generator avoids what the model cannot do, and the entry does not say it: no mapping object for _extend_dict, _subst_vars, _expand_vars and _init_posix; no list or text as ctrl_chars; no text as prev_len; no '{1a}'; no U+03A3.
- frozendict is written as dict in the difftest of getpass, so the type of the answer of _get_terminal_ctrl_chars is not tested.
- The laws are the body in relational form; the computed parts (format fields, the two header patterns, the makefile patterns, bits, list places) are stated on their own and are good.

Run on 3.15.2 (stand-ins only): each difference in verdicts.tsv, but for _expand_vars with | on nt: `_winapi` is missing there, so that one is read from the source and from ChainMap | dict.

Not checked line by line
- the proofs; the counts of wrong functions; shared helpers beyond their statements (Xr, Im, Ft, Sx, Pm), reprN, joinS, sliceD and forA; the coding of values in the difftests.
- citations: function ranges compared with the source, not each one inside docstrings.

In CPython: nothing new beside the registered bug of readline.
