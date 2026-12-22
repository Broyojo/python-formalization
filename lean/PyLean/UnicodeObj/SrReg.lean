import PyLean.Registry
import PyLean.UnicodeObj.SrWrong
import PyLean.UnicodeObj.SrMaketransProps

/-! Registry entries for `unicode_repr`, `unicode_subscript`, `str.maketrans`, `unicode_hash`
and `PyUnicode_FromOrdinal`/`GetLength`/`ReadChar`/`WriteChar` (Objects/unicodeobject.c,
CPython 3.15.2), one whole-body theorem per function (difftest slice `srs`). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.SubRepr

def srsDiffNote : String :=
  "Difftest slice srs (UO_SLICE=srs, fn names sr_*): every kind, both quotes, backslash, \\t \\n \\r, C0/C1 controls, U+007F, U+00A0, U+00AD, U+2028, lone surrogates, unassigned and astral code points, str subclass receivers; indices at 0, +-1, +-len and past, +-sys.maxsize, +-2**63, 2**64, 10**30, bool, an int subclass, __index__ answering, raising or returning a non-int, a 250-character class name (the %.200s cut), objects without __index__; slices with None, +-maxsize, +-2**63 and steps +-1 +-2 +-3 0 in every field; the returned object compared by value, exact type, identity with the receiver, the empty and LATIN1 singletons and the kind (from sys.getsizeof); maketrans with exact dict, frozendict and a dict subclass, str keys of length 0-2 (exact and subclass), int, bool, int-subclass keys whose __hash__ collides or raises during the copy, other keys, and the 2- and 3-argument forms; hash(s) against hash() of the bytes of its kind's buffer; PyUnicode_FromOrdinal (c_int), GetLength, ReadChar (c_ssize_t), WriteChar (c_uint32) through ctypes.pythonapi on PyUnicode_New buffers (fresh, after Py_IncRef, after PyObject_Hash), shared strings, subclass instances and bytes; plus the witness of every wrong function as fixed cases. Seeds 22, 23, 24 x 17000: 100% each; a full run of every slice: 100%."

def srEntries : List Entry := [
  { id := "unicodeobj-sr-repr-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_repr"]
    statement := "repr(s), unicode_repr, for every str (code points up to U+10FFFF): OverflowError('string is too long to generate repr') exactly when the escapes, each quote counted once, exceed PY_SSIZE_T_MAX; otherwise the quote is \" only when s has ' and no \", the chosen quote and the backslash are escaped, \\t \\n \\r written so, every other printable character (Py_UNICODE_ISPRINTABLE, the PRINTABLE flag of the Unicode database tables) copied and every other one escaped \\xhh below U+0100, \\uhhhh below U+10000, \\Uhhhhhhhh above; the first pass's size and maxch make the new object exactly that long, of the canonical kind of its characters, with no unit cut; or PyUnicode_New's MemoryError. Rejects: always the single quote, the kind of the argument, \\x up to U+FFFF, both quotes escaped."
    source := "Python reference (string literals, repr()); str.isprintable docstring; tutorial quote rule; invariant: _PyUnicode_CheckConsistency; unicodeobject.c:12707-12795, stringlib/repr.h:8-95"
    status := .proven, prop := ``ReprExact, thm := some ``reprExact_proven
    notes := "Scope: the signed overflow of osize += squote and osize += 2 after the loop (:12758, :12762; needs more than 2^62 code points) is undefined behaviour, marked modelFuel; PyObject_Malloc failing is not modelled. Wrong functions rejected in repr_rejects (SrWrong.lean). " ++ srsDiffNote },
  { id := "unicodeobj-sr-subscript-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_subscript", "unicode_getitem"]
    statement := "s[item], unicode_subscript, for every str (code points up to U+10FFFF, a length PyUnicode_New accepts), identity, type and item: an index goes through __index__ (its exception), out of Py_ssize_t IndexError(\"cannot fit '%.200s' into an index-sized integer\"), counts from the end when negative, IndexError('string index out of range') outside [-len, len), else the one-character string (the LATIN1 singleton below 256, a new string of the character's kind above); no __index__: TypeError('string indices must be integers, not '%.200s''); a slice reads the step first (ValueError('slice step cannot be zero'), the __index__ exception, TypeError('slice indices must be integers or have an __index__ method')), then start, stop, and selects the characters at range(*slice.indices(len(s))) (unbounded ints, compared with the saturating PySlice_Unpack/AdjustIndices and the size_t cursor), returned as the empty singleton when empty, as s itself for the whole string with step 1 (a new exact str for a subclass instance), through the one-character singletons for other step-1 slices, and as a new string of the canonical kind for every other step (even of one character). Rejects: a subclass returned itself, a one-character extended slice as the singleton, step 0 read as 1, a negative index not counted from the end."
    source := "Python reference, Common Sequence Operations notes 3-5 and slice.indices; invariant: _PyUnicode_CheckConsistency; unicodeobject.c:13804-13871, :11707-11725, :12388-12419, :750-758, :1834-1855; Objects/sliceobject.c:219-262, :264-304, :396-513"
    status := .proven, prop := ``SubscriptExact, thm := some ``subscriptExact_proven
    notes := "Hypotheses: Str.Valid s and len(s) <= newLimit = (PY_SSIZE_T_MAX - 56) / 4 - 1, the length PyUnicode_New accepts for every kind (type invariant, as in the PyUnicode_Concat entries). A bool or int subclass index is an object whose __index__ answers its value (PyLong_Check holds; __index__ is not called). PyObject_Malloc failing is not modelled. Wrong functions rejected in subscript_rejects (SrWrong.lean). " ++ srsDiffNote },
  { id := "unicodeobj-sr-maketrans-from-dict-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_maketrans_from_dict"]
    statement := "unicode_maketrans_from_dict(x, newdict), for every value type, every item list of an exact dict or frozendict and every dict built so far: for each item in order, a str key of length 1 becomes ord(key) (an exact int), a str key of another length raises ValueError('string keys in translatetable must be of length 1'), an int key (int, bool, subclass) is kept as the object, any other key raises TypeError('keys in translate table mustbe strings or integers'); each is assigned with Python's dict semantics (hash(key) first, its exception ending the copy; an equal key, same hash and value, keeps the earlier key object and place and takes the new value), the first failure ending it. Rejects: the later key object kept, every key validated before any is inserted, a str key kept apart from the equal int."
    source := "str.maketrans docstring (unicodeobject.c:13186-13195); dict assignment semantics; unicodeobject.c:13135-13171"
    status := .proven, prop := ``FromDictExact, thm := some ``fromDictExact_proven
    notes := "Scope: an int subclass key overriding __eq__, and a __hash__ that mutates x during the copy, are out of scope; memory exhaustion is not modelled. Wrong functions rejected in fromDict_rejects. " ++ srsDiffNote },
  { id := "unicodeobj-sr-maketrans-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_maketrans_impl", "unicode_maketrans_from_dict"]
    statement := "str.maketrans(x[, y[, z]]), unicode_maketrans_impl after its clinic wrapper, for every value type and argument: with y, x must be a str (TypeError('first maketrans argument must be a string if there is a second argument')) of y's length (ValueError('the first two maketrans arguments must have equal length')), and the new dict maps ord(x[i]) to ord(y[i]) in order (a repeated character keeps its first place and takes the last value), then ord(c) to None for each c of z; without y, x must be an exact dict or frozendict (TypeError('if you give only one argument to maketrans it must be a dict'), a dict subclass included), copied as unicode_maketrans_from_dict's entry states into a new dict. Rejects: z before the pairs, the lengths compared before the type of x, keys and values swapped."
    source := "str.maketrans docstring (unicodeobject.c:13186-13195); unicodeobject.c:13199-13277, :13135-13171"
    status := .proven, prop := ``MaketransExact, thm := some ``maketransExact_proven
    notes := "Scope as unicodeobj-sr-maketrans-from-dict-exact; y and z are str (the clinic wrapper, Objects/clinic/unicodeobject.c.h:1567-1600, refuses anything else first). Wrong functions rejected in maketrans_rejects. " ++ srsDiffNote },
  { id := "unicodeobj-sr-hash-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_hash"]
    statement := "hash(s), unicode_hash, for every str object meeting its type invariants (units fit the kind; the cached hash is -1 or the hash of the contents) and every Py_HashBuffer that never answers -1: the cached hash when set, else Py_HashBuffer of the len * kind bytes of the data (little-endian units), which is what bytes_hash gives a bytes object holding those bytes (for a one-byte kind the code points themselves, so hash(s) == hash(s.encode('latin-1')), the comment above unicode_hash); the hash is stored and a second call answers the same. Rejects: the four-byte buffer for every kind, one byte per code point, the hash not stored."
    source := "comment at unicodeobject.c:11727-11728; invariant: hash stable; unicodeobject.c:11730-11746, bytesobject.c:1713-1724"
    status := .proven, prop := ``HashExact, thm := some ``hashExact_proven
    notes := "Py_HashBuffer (SipHash keyed by the per-process secret) is the oracle hb; the difftest checks hash(s) == hash(bytes(buffer)) for the buffer the model hashes. Wrong functions rejected in hash_rejects (SrApiProps.lean) with hb the buffer length. " ++ srsDiffNote },
  { id := "unicodeobj-sr-fromordinal-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FromOrdinal"]
    statement := "PyUnicode_FromOrdinal(ordinal), for every C int: ValueError('chr() arg not in range(0x110000)') outside 0..0x10FFFF, else the one-character string: the LATIN1 singleton below 256, a new string of the character's kind above. Rejects: 0x110000 accepted, singletons only for ASCII, every character above 255 in the four-byte kind."
    source := "C API docs (PyUnicode_FromOrdinal); unicodeobject.c:3436-3445, :1834-1855"
    status := .proven, prop := ``FromOrdinalExact, thm := some ``fromOrdinalExact_proven
    notes := "Wrong functions rejected in fromOrdinal_rejects (SrApiProps.lean). " ++ srsDiffNote },
  { id := "unicodeobj-sr-getlength-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_GetLength"]
    statement := "PyUnicode_GetLength(unicode), for every object: the number of code points of a str object of any kind, a subclass instance (legacy, non-compact) included; TypeError('bad argument type for built-in operation') for anything else. Rejects: the size in bytes of the data, only an exact str accepted, 0 for a non-str."
    source := "C API docs (PyUnicode_GetLength); unicodeobject.c:4222-4229"
    status := .proven, prop := ``GetLengthExact, thm := some ``getLengthExact_proven
    notes := "Wrong functions rejected in getLength_rejects. " ++ srsDiffNote },
  { id := "unicodeobj-sr-readchar-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_ReadChar"]
    statement := "PyUnicode_ReadChar(unicode, index), for every object and Py_ssize_t index: TypeError('bad argument type for built-in operation') for a non-str, IndexError('string index out of range') outside [0, length) (no negative index counted from the end), else the code point at index, whatever the kind. Rejects: a negative index counted from the end, the bound inclusive, one byte of the data read."
    source := "C API docs (PyUnicode_ReadChar); unicodeobject.c:4232-4248"
    status := .proven, prop := ``ReadCharExact, thm := some ``readCharExact_proven
    notes := "Wrong functions rejected in readChar_rejects. " ++ srsDiffNote },
  { id := "unicodeobj-sr-writechar-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_WriteChar", "unicode_check_modifiable", "_PyUnicode_IsModifiable"]
    statement := "PyUnicode_WriteChar(unicode, index, ch), for every object, Py_ssize_t index and Py_UCS4 ch, and every str object whose units fit its kind: in this order, TypeError('bad argument type for built-in operation') for a non-str or a legacy (non-compact) str such as a subclass instance; IndexError('string index out of range') outside [0, length); SystemError('Cannot modify a string currently used') for a subclass instance, a reference count other than 1, a cached hash or an interned string; ValueError('character out of range') above the largest character of the object's kind (0x7f, 0xff, 0xffff, 0x10ffff); else the one unit replaced, never cut by the kind. Rejects: a hashed string written, the character checked against MAX_UNICODE, the modifiable check before the index check."
    source := "C API docs (PyUnicode_WriteChar: 'the string must not be shared, or have been hashed yet'); unicodeobject.c:4251-4270, :1374-1382, :1748-1766"
    status := .proven, prop := ``WriteCharExact, thm := some ``writeCharExact_proven
    notes := "Scope: the reference count, cached hash and interned flag are inputs (no heap model); the default build (in free-threaded builds _PyObject_IsUniquelyReferenced also depends on the calling thread). Wrong functions rejected in writeChar_rejects. " ++ srsDiffNote }
]

end PyLean.UnicodeObj
