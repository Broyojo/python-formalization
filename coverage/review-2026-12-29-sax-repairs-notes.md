# Notes, reviewer BN

## Limits that the English lacks (or mend the model)
- sax-generator: "A float is an object that is asked" (would repair the five float rows), or mend ifV / addM / Method / StrOf for fltV.
- sax-generator: "a nan is a key by its bits; CPython finds it only as the same object."
- sax-generator: "the members of an instance of a subclass of tuple are compared as they are, not by their text or their own members."
- sax-generator: "the text of a float, which only the start of a tag writes" is not right: startDocument, endElement and processingInstruction write it too (there it is asked).
- sax-escape: "an instance of a subclass of str has no __buffer__ of its own"; the sentence "bytes with an object among the arguments of replace are one call" is out of date, also in sax-generator.
- sax-escape, sax-reader, sax-handler, sax-exceptions, sax-expat: "a float is an object"; "a subclass of str has no __rmod__ of its own".
- imaplib-idle: no sentence on a container that is in itself or on RecursionError in %r.
- Out of date, the mark is gone since the mend: shelve-read, shelve-write, shelve-kinds ("a tuple with other members than None and texts as a key has the mark"), xmlrpc-dispatcher (the same for a name), imaplib-open (the same for attr).

## Counted rows on the changed helpers (Part 2)
- Wrong: __dict_replace, escape, unescape (sax-escape), by the same mend that is in quoteattr. No row of Dt, Im, Po, Ft, Sv, Xr, Xs found wrong.
- repr of any depth: reprV takes its fuel from the size of the value and reprV_enough proves it enough; () , (x,), {}, dict order and a member that raises are right; sets and frozensets are objects only, so they are asked.
- keys: exact rational comparison, so 2**53+1 and 2.0**53 are two keys, as in CPython (run). Key hashes come before ==.
- fltV is out of scope in Im, Po, Ft, Xr, Xs, where the entries call a float an object.
- TextLibs/Pm/Web uses replaceAny too, but only with plain texts as the key, so the __buffer__ case does not reach it.

## The older plain-only comparisons: right as they are
- Dt/Cases, Finder (`is`, so identity), FinderLaw, Script (text keys); Dt eqM.
- Ut/Checks eqB, SuiteRun sameK, Case neM, Kall unlike and memberEq: only None, bool, int, text and empty containers are computed, all else asks "==".
- Xr/Values ifZero and eqRaw: a float is an object there and is asked; two containers are asked.

## Run on 3.15.2
- All float, nan, namedtuple and __buffer__ cases of verdicts.tsv; the CPython side only, the Lean side is by reading.
- The alias tables, rewritten by me in Python, against codecs.lookup: 20,000 spellings (case, separators, added marks), 0 differences.
- Difftest generators: no float as prefix, content, element name or attribute value; no nan; no str subclass with __buffer__; no tuple subclass as a name in textlibs_expatreader.py. Add these.

## Not checked line by line
- The proof scripts, the bodies of all *_wrong theorems, unicodeRepr, bytesRepr, cutUtf8, utf8Decode, the shared generator code; that the build and the audit pass.

## Pattern
- A new shape of value (fltV, a dict inside) went into helpers whose truth test and type name do not know it; one caller was mended (_qname) and the others not.
