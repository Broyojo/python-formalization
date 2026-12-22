import PyLean.Registry
import PyLean.UnicodeObj.FromFormatLoopSpec

/-! Registry entries for the `PyUnicode_FromFormat` family, one whole-body theorem per function
(Objects/unicodeobject.c:2576-3192, difftest slice `ffmt`). -/

namespace PyLean.UnicodeObj

open PyLean.Registry

/-- What the difftest of every entry below ran. -/
def ffmtDiffNote : String :=
  "Difftest slice ffmt (UO_SLICE=ffmt, fn fmt_fromformat, PyUnicode_FromFormat through ctypes with every argument of the C type va_arg asks for): flags - 0 # in every order and repeated, widths 0 1 2 5 12 40 and with leading zeros, '*' widths and precisions 0..40, negative and INT_MIN, precisions with digits, '.' alone and '.*', 19- and 20-digit widths and precisions around PY_SSIZE_T_MAX (with an unknown conversion, so that nothing is allocated), every length modifier on every conversion, integers at the limits of int, unsigned int, long, unsigned long, long long, size_t, Py_ssize_t, ptrdiff_t, intmax_t, uintmax_t, %c from -2**31 to 0x110000, %p of NULL, small and 2**64-1, UTF-8 strings with two-, three- and four-byte characters straddling the precision, invalid and overlong bytes, surrogates, embedded NUL, wchar_t strings with NUL, 0x110000, 0xffffffff, 0x80000000 and lone surrogates, str arguments of every kind, objects whose __str__/__repr__ answer or raise, %T/%N of static and heap types with module str, None, builtins, __main__ or no __module__ at all, %N of non-types, unknown conversions (y h q L n %), a trailing '%' or length modifier, '%%', NUL inside the format, non-ASCII bytes before and after a NUL and after a failing directive; plus the witness of every wrong function named in FromFormatSpec.lean, FromFormatArgSpec.lean and FromFormatLoopSpec.lean, run as fixed cases. Not run: a negative '*' precision with %U, %V of an object, %S, %R, %A, %T, %N (the crash of unicodeobj-fromformat-no-negative-copy), mismatched varargs (undefined behaviour), and widths or precisions that make CPython allocate gigabytes. Seeds 1, 2, 3 x 17000: 100% each; a full run of every slice: 100%."

/-- What is outside every entry below. -/
def ffmtScopeNote : String :=
  "Scope: the arguments carry their C types; va_arg of another type, a NULL where the documentation asks for a string or an object, and too few arguments are undefined behaviour, which the model marks with modelFuel and never presents as an outcome. Sizes and %p are the pod's (x86_64 Linux, glibc: int and wchar_t 32 bits, NULL printed '(nil)'). Not modelled: allocation failure (MemoryError for widths and precisions of gigabytes), writer->overallocate (memory only), the signed overflow of precision + sign at :2882 (needs a precision of PY_SSIZE_T_MAX). The objects of %S, %R and %A are those of GObj; type objects and instances of named classes are given to %T and %N."

def fromFormatEntries : List Entry := [
  { id := "unicodeobj-fromformat-write-str-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_fromformat_write_str"]
    statement := "unicode_fromformat_write_str(writer, str, width, precision, flags), for every writer (invariant: its capacity is what its characters need), str, width, precision and flags: precision below -1 (the sentinel -2 of a negative '*') copies a negative count (the negCopy marker); otherwise it appends the first precision code points of str (all for -1), padded with spaces to width characters, after them with F_LJUST and before them otherwise, a width up to the length adding nothing and cutting nothing; the writer keeps the capacity its characters need. Rejects: precision ignored, padding always on the left, width measured before the precision cut, a width that cuts."
    source := "C API docs (PyUnicode_FromFormat: the width formatter unit is characters; the precision unit is characters for %A %U %S %R %V with an object); invariant: _PyUnicode_CheckConsistency; unicodeobject.c:2576-2620"
    status := .proven, prop := ``WriteStrExact, thm := some ``writeStrExact_proven
    notes := "Hypothesis: WInv w, the writer's type invariant. Wrong functions rejected in writeStr_rejects. " ++ ffmtScopeNote ++ " " ++ ffmtDiffNote },
  { id := "unicodeobj-fromformat-write-utf8-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_fromformat_write_utf8"]
    statement := "unicode_fromformat_write_utf8(writer, str, width, precision, flags), for every writer, byte string, width, precision and flags: it reads the bytes before the first NUL, at most precision of them (all for -1, none for a negative precision); decodes them as UTF-8 with errors='replace', and when the scan stopped at the precision (length == precision) leaves a trailing incomplete sequence undecoded instead of replacing it; and appends the text padded with spaces to width characters on the side of F_LJUST. Both branches (straight into the writer for width < 0, through a str and unicode_fromformat_write_str otherwise) give this. Rejects: precision counted in characters, the cut sequence replaced by U+FFFD, bytes after the NUL read, the width counted in bytes."
    source := "C API docs (PyUnicode_FromFormat: %s is a null-terminated C character array; the precision unit is bytes for %s, the width unit characters); unicodeobject.c:2622-2661, :5403-5441 (_PyUnicode_DecodeUTF8Writer)"
    status := .proven, prop := ``WriteUtf8Exact, thm := some ``writeUtf8Exact_proven
    notes := "Hypothesis: WInv w. The decoder is the modelled UTF-8 decoder (utf8Decode, utf8DecodeStateful, CodecUtf8.lean). Wrong functions rejected in writeUtf8_rejects. " ++ ffmtScopeNote ++ " " ++ ffmtDiffNote },
  { id := "unicodeobj-fromformat-write-wcstr-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_fromformat_write_wcstr"]
    statement := "unicode_fromformat_write_wcstr(writer, str, width, precision, flags), for every writer, wchar_t string, width, precision and flags: it reads the units before the first NUL, at most precision of them (all for -1, none for a negative precision); the first of them above U+10FFFF raises ValueError('character U+%x is not in range [U+0000; U+10ffff]') with nothing written; otherwise the characters are appended, padded with spaces to width on the side of F_LJUST. Both branches (PyUnicodeWriter_WriteWideChar for width < 0, PyUnicode_FromWideChar then unicode_fromformat_write_str) agree, error included. Rejects: units after the NUL read, out of range units dropped, the error naming the largest unit, the whole string checked rather than what the precision keeps."
    source := "C API docs (PyUnicode_FromFormat: %ls is a const wchar_t*; the precision unit is wchar_t items); unicodeobject.c:2663-2690, :1601-1637, :1913-1969 (PyUnicode_FromWideChar), :1972-2020 (PyUnicodeWriter_WriteWideChar)"
    status := .proven, prop := ``WriteWcstrExact, thm := some ``writeWcstrExact_proven
    notes := "Hypothesis: WInv w. wchar_t is four bytes on the pod, so no surrogate pairs are joined. Wrong functions rejected in writeWcstr_rejects. " ++ ffmtScopeNote ++ " " ++ ffmtDiffNote },
  { id := "unicodeobj-fromformat-arg-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_fromformat_arg", "unicode_fromformat_write_str", "unicode_fromformat_write_utf8",
      "unicode_fromformat_write_wcstr"]
    statement := "unicode_fromformat_arg(writer, f, vargs) at a '%', for every writer, format and typed argument list: '%%' writes '%'; otherwise the flags are the run of - 0 # (any order, repeated); the width is '*' (an int: absolute value, negative sets -) or digits (ValueError('width too big') exactly when their value exceeds PY_SSIZE_T_MAX, leading zeros being the 0 flag) or none; the precision is '.*' (an int, negative giving -2, not 'omitted'), '.' and digits (ValueError('precision too big') above PY_SSIZE_T_MAX, leading zeros allowed) or none ('.' alone included); the length is ll, l, z, t or j; then SystemError('invalid format string: <format from the %>') for an unknown conversion, a NUL, a length on anything but d i o u x X s V, a length other than l on s V, or width, precision or length on c p; else c (an int, OverflowError('character argument not in range(0x110000)') outside 0..0x10FFFF), d i o u x X (the C type of the length, signed for d i, unsigned for o u x X, ptrdiff_t for t: at least precision digits, zeros in front, the sign, then the width with spaces on the side of -, or with 0 and no - zeros between sign and digits even with a precision), p (glibc's %p with 0x added: 0x(nil) for NULL), s (UTF-8 or with l wchar_t, as unicode_fromformat_write_utf8/_wcstr), U, V (the object, else the string), S R A (str(), repr(), ascii(), their exception), T (the fully qualified name of the type, ':' with #; 'type' for a type object; AttributeError('__module__') for a heap type with none), N (the same of a type; TypeError('%N argument must be a type') for any other object), each through unicode_fromformat_write_str; the arguments are taken in order and the rest of the format returned. Rejects: the 0 flag ignored with a precision (C), unknown conversions copied (before 3.12), + taken as a flag, a negative '*' precision taken as omitted (C), 20-digit precisions refused."
    source := "C API docs (PyUnicode_FromFormat: the specifier components in order, the flag table, the length modifier table, the conversion table, both notes; versionchanged 3.12: an unrecognized format character sets SystemError); C11 7.21.6.1; unicodeobject.c:2698-3113, Objects/typeobject.c:1642-1667, :1693-1730"
    status := .proven, prop := ``FromFormatArgExact, thm := some ``fromFormatArgExact_proven
    notes := "Hypothesis: WInv w. The writers are pinned by the three entries above. Wrong functions rejected in fromFormatArg_rejects. " ++ ffmtScopeNote ++ " " ++ ffmtDiffNote },
  { id := "unicodeobj-fromformat-loop-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_from_format", "unicode_fromformat_arg"]
    statement := "unicode_from_format(writer, format, vargs), for every writer, format and typed argument list: the format ends at its first NUL; the first byte above 127 before it raises ValueError('PyUnicode_FromFormatV() expects an ASCII-encoded format string, got a non-ASCII byte: 0x%02x') before any argument is read or anything written; otherwise every character but '%' is copied and every '%' starts a specifier (unicode_fromformat_arg's documented reading), the loop always ends, and the first failing specifier ends the call with the text of everything before it still in the writer. Rejects: the ASCII check reading past the NUL, naming the last non-ASCII byte, coming after the specifiers, a trailing '%' copied."
    source := "C API docs (PyUnicode_FromFormat: an ASCII-encoded format string; arguments correspond exactly to the format characters); unicodeobject.c:3115-3167"
    status := .proven, prop := ``UnicodeFromFormatExact, thm := some ``unicodeFromFormatExact_proven
    notes := "Hypothesis: WInv w. Wrong functions rejected in unicodeFromFormat_rejects. " ++ ffmtScopeNote ++ " " ++ ffmtDiffNote },
  { id := "unicodeobj-fromformat-v-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FromFormatV", "unicode_from_format"]
    statement := "PyUnicode_FromFormatV(format, vargs), for every format and typed va_list: the exception of unicode_from_format with nothing returned (NULL), or a str holding exactly the documented text of the format, of the canonical kind of its characters (ASCII when they all are, whatever the arguments were, a precision having cut a wide character included). Rejects: the kind of the widest argument, the text before a failure returned, the ASCII kind lost."
    source := "C API docs (PyUnicode_FromFormatV: identical to PyUnicode_FromFormat except that it takes a va_list); invariant: _PyUnicode_CheckConsistency; unicodeobject.c:3169-3180"
    status := .proven, prop := ``FromFormatVExact, thm := some ``fromFormatVExact_proven
    notes := "No hypothesis. Wrong functions rejected in fromFormatV_rejects. " ++ ffmtScopeNote ++ " " ++ ffmtDiffNote },
  { id := "unicodeobj-fromformat-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FromFormat", "PyUnicode_FromFormatV"]
    statement := "PyUnicode_FromFormat(format, ...), for every format and every argument list of the C types the format asks for, in order: the same as PyUnicode_FromFormatV with those arguments as its va_list, that is the documented text as a str of its canonical kind, or the exception. Rejects: the arguments read from the end, the text before a failure returned, the kind of the widest argument."
    source := "C API docs (PyUnicode_FromFormat: the variable arguments must be C types and must correspond exactly to the format characters); unicodeobject.c:3182-3192"
    status := .proven, prop := ``FromFormatExact, thm := some ``fromFormatExact_proven
    notes := "No hypothesis. Wrong functions rejected in fromFormat_rejects. " ++ ffmtScopeNote ++ " " ++ ffmtDiffNote }
]

end PyLean.UnicodeObj
