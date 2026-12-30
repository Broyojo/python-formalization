# Missing limits (entry id: sentence to add)
- wsgiref-validate-validator, -wrappers, -checks (wvTest text "computed at any depth"): "A container so deep that repr() of CPython raises RecursionError is out of scope." Checked: 20000 levels work, 200000 raise 'RecursionError: Stack overflow ... while getting the repr of an object'. I did NOT mark rows HOLLOW for this limit of the C stack. Read strictly, it touches check_string_type, validator, IteratorWrapper.__next__ and the checks other than check_iterator (check_status only through check_string_type).
- wsgiref-validate-wrappers: "A list or dict that writelines() is given does not change while it is written." (row HOLLOW without it)
- wsgiref-validate-wrappers: "The making of the generator by InputWrapper.__iter__() is not in the law; that it reads nothing before the first next() is not stated." The law puts nothing between __iter__() and the first next(), so a function that reads the first line at once is not told apart.
- wsgiref-headers-read: "self is no None, bool, int or text in __repr__." (or give __class__ of these)
- wsgiref-util: "An answer of lower() that is a set is out of scope: `in` of a set takes it as a frozenset."
- wsgiref-handlers-date-environ: that sys.platform is compared with 'win32' is in the English of the statement but not in the proposition; the notes call it a parameter.

# Patterns
- readP and meth give AttributeError for every name asked of None, a bool, an int or a text. The doc of readP says that it is for names which these do not have. Two uses break this: `encode` in demoApp and `__class__` in hRepr. I searched all six files for others: replace, lower, upper, strip, split and endswith are behind TextOr, so they are right.
- A difftest hides such a use when its generator never gives the plain value: getvalue() gives an object or None; self is always an object.
- itemsU takes a list as a value, so a loop with a call of the outside in it cannot see the list change. Headers and checks write this as a limit, wrappers do not.

# Rows
- read_environ should also name wsgiref-handler-cgi (_needs_transcode); add_header also wsgiref-headers-read (_formatparam).
- Constant bodies: 14 (ten of types.py, two __iter__ that give self, two close). One reading, setting or call: 12 (__len__, __getitem__, server_bind, get_app, set_app, get_stderr, four __init__ of wrappers, flush, PartialIteratorWrapper.__iter__).

# Not checked line by line
- The proofs (..._iff); I read the propositions and models. Build and audit are left to the gate.
- The Wrong*.lean proofs, and Diff.lean; I read the L definitions and the demoApp part of WrongSimple.lean.
- Helpers of other modules: the tables of unicodeLower, unicodeUpper and unicodeRepr, isSpace, Words, encodeBy, F64 addition, the text of limitX, loopM and LoopFrom.
- The difftests were read, not run. My checks on 3.15.2 were two short scripts over stdin; no temporary directory was made there.
- wsgiref on win32: read_environ's branch was compared with the source only.
