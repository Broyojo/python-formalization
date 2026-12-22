import PyLean.Registry
import PyLean.UnicodeObj.RepTabProps
import PyLean.UnicodeObj.RepTabPred

/-! Registry entries for `unicode_repeat`, `unicode_expandtabs_impl`, `unicode_str`,
`unicode_getnewargs`, `unicode_sizeof_impl` and `str.isspace`/`isalpha`/`isalnum`/`istitle`
(Objects/unicodeobject.c, difftest slice `rtx`). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.RepTab

def rtxEntries : List Entry := [
  { id := "unicodeobj-rtx-repeat-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_repeat"]
    statement := "unicode_repeat(str, len), for every str argument (exact or subclass, valid), every Py_ssize_t len and both outcomes of PyObject_Malloc: len < 1 gives the empty singleton; len = 1 the argument itself when exact, else an exact copy of its canonical kind or MemoryError; otherwise OverflowError('repeated string is too long') exactly when len * len(s) > PY_SSIZE_T_MAX, else the empty singleton for '', else a new exact str of s's canonical kind holding len copies of s (through the one-character fill with its unit casts and through _PyBytes_Repeat's doubling memcpy over the little-endian bytes), or MemoryError when PyUnicode_New refuses the size or the allocation fails."
    source := "sequence repetition docs (s * n: n copies, n <= 0 empty); invariant: _PyUnicode_CheckConsistency (canonical kind); unicodeobject.c:12561-12612; Objects/bytesobject.c:3646-3666"
    status := .proven, prop := ``RepeatExact, thm := some ``repeatExact_proven
    notes := "_PyBytes_Repeat (Objects/bytesobject.c) is modelled over any unit of copy and applied to the bytes. Difftest slice rtx (rtx_repeat, through operator.mul so the site is not specialized; the BINARY_OP_EXTEND twin is bugs/bytesobj-seq-repeat-specialized-overflow-message): every kind, subclass instances, counts 0, 1, ±2**63, ±2**64, sys.maxsize // len and the values around it, __index__ objects that answer, raise or return a non-int, float/list/bytes/dict counts." },
  { id := "unicodeobj-rtx-expandtabs-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_expandtabs_impl"]
    statement := "unicode_expandtabs_impl(self, tabsize), for every str argument (valid, length a Py_ssize_t), every tab size and both outcomes of PyObject_Malloc: without a tab the argument itself when exact (else an exact copy or MemoryError); with a tab, OverflowError('new string is too long') exactly when the documented expansion (spaces up to the next multiple of tabsize, column reset by \\n and \\r, tabs deleted for tabsize <= 0) is longer than PY_SSIZE_T_MAX, else that expansion as _PyUnicode_Result returns it (empty singleton, LATIN1 singleton, or a new string of its canonical kind), or MemoryError."
    source := "str.expandtabs docs; unicodeobject.c:11609-11682"
    status := .proven, prop := ``ExpandtabsExact, thm := some ``expandtabsExact_proven
    notes := "Difftest slice rtx (rtx_expandtabs, through the clinic wrapper and PyLong_AsInt): tab sizes INT_MIN - 1, INT_MIN, negative, 0..17, INT_MAX, INT_MAX + 1, sys.maxsize, 2**64 and __index__ objects; strings of tabs, \\n, \\r, NEL, U+2028, U+001C and wide characters." },
  { id := "unicodeobj-rtx-str-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_str", "unicode_result_unchanged"]
    statement := "str.__str__ (unicode_str, i.e. unicode_result_unchanged), for every str argument and both outcomes of PyObject_Malloc: an exact str is returned itself; a subclass instance gives a new exact str of the canonical kind with the same code points (the empty singleton for ''), or MemoryError."
    source := "str() docs (str(object) returns object.__str__()); unicodeobject.c:13115-13118, :750-758, :2435-2455"
    status := .proven, prop := ``StrExact, thm := some ``strExact_proven
    notes := "Difftest slice rtx (rtx_str with op str): exact and subclass strings of every kind, identity and kind of the result." },
  { id := "unicodeobj-rtx-getnewargs-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_getnewargs"]
    statement := "str.__getnewargs__ (unicode_getnewargs), for every str argument and both outcomes of the copy's and the tuple's allocation: a 1-tuple holding a new exact str copy of the canonical kind (never the argument, not the LATIN1 singleton; the empty singleton for ''), MemoryError when either allocation fails."
    source := "pickle protocol (__getnewargs__); unicodeobject.c:13557-13563, :2435-2455"
    status := .proven, prop := ``GetnewargsExact, thm := some ``getnewargsExact_proven
    notes := "Difftest slice rtx (rtx_str with op getnewargs)." },
  { id := "unicodeobj-rtx-sizeof-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_sizeof_impl"]
    statement := "str.__sizeof__ (unicode_sizeof_impl), for every string, before and after PyUnicode_AsUTF8: an exact str takes 41 + len bytes when ASCII, else 56 + (len + 1) * the width of its canonical kind plus len(UTF-8) + 1 once the UTF-8 is cached (none for a lone surrogate); a str subclass instance takes 64 + (len + 1) * width, plus the cached UTF-8 only when it is not ASCII (an ASCII one shares its data)."
    source := "sys.getsizeof / object.__sizeof__ docs (the object's size in bytes); unicodeobject.c:13528-13554, :176-181, :13975-14049"
    status := .proven, prop := ``SizeofExact, thm := some ``sizeofExact_proven
    notes := "The object layouts (exactObj, subObj) are those of PyUnicode_New and unicode_subtype_new on a 64-bit build. Difftest slice rtx (rtx_sizeof: exact and subclass strings of every kind, PyUnicode_AsUTF8AndSize through ctypes or not, lone surrogates)." },
  { id := "unicodeobj-rtx-isspace-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_isspace_impl"]
    statement := "str.isspace holds exactly for a non-empty string of Py_UNICODE_ISSPACE characters (one-character shortcut, empty case and loop alike), and on Latin-1 those are TAB..CR, U+001C..U+001F, SPACE, NEL and NO-BREAK SPACE."
    source := "str.isspace docstring and docs (whitespace: category Zs or bidi WS, B, S); unicodeobject.c:11942-11968"
    status := .proven, prop := ``IsSpaceDoc, thm := some ``isSpaceDoc_proven
    notes := "Above Latin-1 the predicate is the generated table (Ctype.lean), checked on every code point by the text_sweep difftest. Difftest slice rtx (rtx_is)." },
  { id := "unicodeobj-rtx-isalpha-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_isalpha_impl"]
    statement := "str.isalpha holds exactly for a non-empty string of _PyUnicode_IsAlpha characters, and on Latin-1 those are A-Z, a-z, ª, µ, º, À-Ö, Ø-ö, ø-ÿ."
    source := "str.isalpha docstring and docs (categories Lm, Lt, Lu, Ll, Lo); unicodeobject.c:11980-12005"
    status := .proven, prop := ``IsAlphaDoc, thm := some ``isAlphaDoc_proven
    notes := "Difftest slice rtx (rtx_is), every Latin-1 character and wide samples." },
  { id := "unicodeobj-rtx-isalnum-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_isalnum_impl"]
    statement := "str.isalnum holds exactly for a non-empty string of characters for which isalpha, isdecimal, isdigit or isnumeric holds, and on Latin-1 those are the letters, 0-9, ², ³, ¹, ¼, ½, ¾."
    source := "str.isalnum docstring and docs (c.isalpha() or c.isdecimal() or c.isdigit() or c.isnumeric()); unicodeobject.c:12018-12045"
    status := .proven, prop := ``IsAlnumDoc, thm := some ``isAlnumDoc_proven
    notes := "Difftest slice rtx (rtx_is)." },
  { id := "unicodeobj-rtx-istitle-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_istitle_impl"]
    statement := "For every valid string, str.istitle holds exactly when some character is cased and every upper- or titlecase character follows no cased character while every lowercase character follows a cased one, through the one-character shortcut, the empty case and the loop."
    source := "str.istitle docstring ('upper- and title-case characters may only follow uncased characters and lowercase characters only cased ones'); unicodeobject.c:11886-11930"
    status := .proven, prop := ``IsTitleDoc, thm := some ``isTitleDoc_proven
    notes := "Difftest slice rtx (rtx_is): titlecase letters (U+01C5, U+1F88), Greek, Deseret, digits and separators." }
]

end PyLean.UnicodeObj
