# revBI: xml/sax/saxutils.py and expatreader.py

Every HOLLOW is an input inside the statement on which 3.15.2 differs from the law. In no row did a plausible wrong control flow, order or argument pass.

Sentences that would repair the rows if modelling is not wanted:
- sax-generator, sax-expat: "The value of % is no instance of a subclass of tuple, which % would take apart." (also sax-escape, for what replace gives)
- sax-generator, sax-expat, sax-expat-handlers: "The text of a container that is nested more than nine deep, or in itself, has the mark of a missing shape."
- sax-generator: "A uri that is a tuple with other members than None and texts has the mark of a missing shape, and a key with an own == that is equal to another key (5.0 and 5 too) is not modelled." (Sv/Entries.lean has this sentence)
- sax-escape: the same for a key of entities with an own ==.
- sax-generator: replace "under each name that CPython gives them" by "under the names that CPython knows without its registry of codecs; the aliases l1, latin, cp819, u8, utf, 646 are not modelled".
- sax-generator: "attrs that is changed while it is gone through is not modelled" (now said for entities only).
- sax-expat-handlers: "What split() of an object as the name of an element gives is a list."

Other limits to add, no verdict hangs on them:
- sax-expat: "the next object" is a number in the state (bookkeeping of new lists and dicts).

The asked limit, bytes or objects as names of attributes: it is in sax-expat-handlers, and pyexpat gives str only, so it is no common case. The difftest also narrows Obj.split to lists for the name of an element, which is not in the entry.

Not checked line by line: the proof terms (that the build passes is taken from the gate); shared lemmas *_iff, *_le; fromUtf8/asciiOf and repr of str/bytes; the bodies of all wrong functions of ExpatWrong.lean behind setContentHandler (names and comments read in part); World/script code of the shared difftest modules.
Temporary files: none made on pc.
