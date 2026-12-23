import PyLean.Registry
import PyLean.UnicodeObj.CodecsInit

/-! Registry entries for the last rows of `Python/codecs.c`: the incremental getters of a codec
object, `get_standard_encoding` and `_PyCodec_InitRegistry`. -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.Codecs

def codecsInitEntries : List Entry := [
  { id := "unicodeobj-codecs-info-incremental", pyFile := "Python/codecs.c"
    pyFns := ["_PyCodecInfo_GetIncrementalDecoder", "_PyCodecInfo_GetIncrementalEncoder",
      "codec_makeincrementalcodec"]
    statement := "For every codec object, errors and Python world: _PyCodecInfo_GetIncrementalDecoder/Encoder (what io.TextIOWrapper calls) propagate the error of reading incrementaldecoder/incrementalencoder without calling anything, raise AttributeError naming the type and that attribute when it is absent, and otherwise call the attribute, whatever it is (None included), with (errors,) or no argument, keeping the registry operations that call performs; whenever the attribute is not None this equals codecs.getincrementaldecoder/encoder's attribute read followed by the call _pyio.TextIOWrapper makes."
    source := "codecs.rst, CodecInfo.incrementalencoder/incrementaldecoder (factories); twin: _pyio.TextIOWrapper calls codecs.getincrementaldecoder(encoding)(errors); smoke-tested through io.TextIOWrapper on 3.15.2 (missing attribute on a raw tuple, None, raising __getattribute__, raising factory, errors passed)"
    status := .proven, prop := ``InfoIncremental, thm := some ``infoIncremental_proven
    notes := "A None attribute: C calls it (TypeError \"'NoneType' object is not callable\"), _pyio raises LookupError(encoding); the same design difference as unicodeobj-codecs-capi-matches-lib, recorded, not filed. Attribute reads perform no registry operations in the World (scope)." },
  { id := "unicodeobj-codecs-std-encoding-impl", pyFile := "Python/codecs.c"
    pyFns := ["get_standard_encoding_impl"]
    statement := "For every C string, get_standard_encoding_impl reads no byte past the terminating NUL and returns ENC_UTF8 exactly for utf[-_]?8 (utf in any case) and cp65001 (lower case only), ENC_UTF16LE/BE for utf[-_]?16 followed by nothing (little-endian build) or by [-_]?le/be in any case, the same for 32, and ENC_UNKNOWN otherwise."
    source := "invariant: no read past the NUL (the guard 3.15 added at codecs.c:1172 and :1192); codecs.rst, Error Handlers: surrogatepass applies to utf-8, utf-16, utf-32, utf-16-be, utf-16-le, utf-32-be, utf-32-le; smoke-tested on 3.15.2 (UTF-16-LE, utf_16_Be, utf16, cp65001 recognised; utf-16-, CP65001, utf--8, utf-32-b, utf-8- not)"
    status := .proven, prop := ``StdImplSpec, thm := some ``stdImplSpec_proven },
  { id := "unicodeobj-codecs-std-encoding", pyFile := "Python/codecs.c"
    pyFns := ["get_standard_encoding"]
    statement := "For every str in the exception's encoding attribute, get_standard_encoding fails with the UTF-8 encoder's UnicodeEncodeError on a lone surrogate and otherwise gives the code of the UTF-8 bytes up to the first NUL (so 'utf-8\\x00junk' is UTF-8); the seven names the documentation lists for surrogatepass get their byte order, utf-16 and utf-32 the little-endian one."
    source := "codecs.rst, Error Handlers (surrogatepass); difftest codecs_handler with exc.encoding set to grammar spellings and one-edit variants"
    status := .proven, prop := ``StdEncodingSpec, thm := some ``stdEncodingSpec_proven
    notes := "*bytelength is written on some unknown names (utf-16-x sets 2); the handler bails before reading it, so the model ties it to the code." },
  { id := "unicodeobj-codecs-init-registry", pyFile := "Python/codecs.c"
    pyFns := ["_PyCodec_InitRegistry"]
    statement := "After start-up, for every outcome of importing encodings that succeeds: the search path is what the import registered, the cache is empty, codecs.lookup_error finds a function for exactly the eight names _codecs._unregister_error refuses, each a distinct builtin whose row runs the handler the documentation describes under that name; its __name__ is <name>_errors except surrogatepass and surrogateescape, which are named alike and have no __doc__; a failed import is a fatal start-up error."
    source := "codecs.rst, Error Handlers (the eight builtin names and what each does); difftest codecs_init (__name__, __doc__, type, METH_O refusals) and codecs_handler (every handler through the start-up registry row)"
    status := .proven, prop := ``InitRegistryDoc, thm := some ``initRegistryDoc_proven
    notes := "Allocation failures (PyStatus_NoMemory) are not modelled. The METH_O refusals are Objects/methodobject.c; they are modelled in callRow because they print ml_name." }
]

end PyLean.UnicodeObj
