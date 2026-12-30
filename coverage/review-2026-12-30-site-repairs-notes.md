# revBS: 25 rows (site 19, socket 1, wsgiref 5) and the counted rows under the new scope text
24 FAITHFUL, 1 HOLLOW (read_environ); 5 counted rows HOLLOW by the scope rule.

## Limits that the English lacks (entry id: sentence to add)
- site-startup-files: "`in`, add(), append() and setdefault() of _processed_sitedirs, _known_paths, _path_entries, _importexecs and _entrypoints are calls of the outside, also for the real sets, lists and dicts." (site-startup-apply says this for `in`; here it is silent. The order of the calls is fixed, so no row is HOLLOW for it.)
- site-startup-apply: "A file name that is bytes, which addpackage() can give, is left out." (now only as 'texts, None or numbers')
- wsgiref-simple-server: "What getvalue() gives is an answer of the outside; that it is what was printed is not stated."
- socket-sendfile, socket-pairs, wsgiref-handler-run, wsgiref-util, wsgiref-handlers-date-environ: no sentence helps, the limits drop cases that the scope rule puts inside (see verdicts.tsv).

## NOT THE SHAPE in Wh and Sk against the scope rule
- Reachable inside the scope: countOf (Sk/Send.lean:49, 158) for an IntEnum; timesM (Sk/Net.lean:14) for a float, text, list or bytes; errorOut (Wh/Base.lean:258) for a dict, float or bytearray; shiftM (Wh/Util.lean:132) for a subclass of str; recode (Wh/Util.lean:298, Hs.encodeS) for an encoding other than utf-8. All but the IntEnum are written in the notes of the entry; the rule does not allow these limits.
- Not reachable by a real value, or excluded by the documentation: wholeM (data of recvmsg()), send() and st_size answers, slashed, lengthCheck and rootCheck (check_environ has refused other types before), intM, dateM (gmtime), assert_, lineOut and recordOut (format_exception), textAttr (os.name, os.sep, sys.platform), twoOf and warnFuture (version_info), cfgLine (lines of a text file), historyM (classes of the console), noPartX (os.path.join gives a plain str), shiftText (never).
- I judged from the definitions with badShape in these two directories; badShape of helpers in Ut, Sl, Hs, Dt (listU, asX, textAt) was followed only where my rows use it.

## Patterns
- The scope text is shared by all entries, the limits in the notes are older. "covered unless the entry names one that is not" lets each entry take out what AGENTS.md puts inside.
- A clause that gives badShape tells wrong functions apart formally only; count a wrong function as refuted when a real outcome differs.

## Run on 3.15.2 (one short script over stdin, no temporary directory)
Eleven kinds of fileno() in repr(socket), None as self, IntEnum count, five kinds of maxfds, three kinds of error_headers, a str subclass as PATH_INFO, demo_app with a real environ, abs_paths with None in sys.modules, the encodings of two locales.

## Not checked line by line
- The proofs (_iff) and the evaluation of the wrong functions; build and audit are left to the gate. That entries are proven is from coverage/registry.tsv.
- Shared helpers taken as before: RepW, Fmt, Str, Hs.Hashed, keyEq, Trim, lowerT', strSplitlines, codecOf, FltInt, IterLeft, LoopFrom.
- The difftests were read, not run. The seeds and 100% are the author's.
- The other counted rows of Wh and Sk: only the changed definitions, the scope text and the badShape places.
- nt branches of register_readline were compared with the source only.
- Citation comments in Wh/Start3.lean are off by one or two lines in places: "From the user's site-packages on (:1084-1097)" begins at 1083.
