import PyLean.Registry
import PyLean.JsonMod.ApiObjWrong

/-! Registry entries of Lib/json/__init__.py: the bodies over any objects (ApiObj*.lean). -/

namespace PyLean.JsonMod

open PyLean.Registry PyLean.JsonMod.ApiObj

namespace ApiObj

def DumpsBody : Prop := DumpsIs @dumps
theorem dumpsBody_proven : DumpsBody := dumps_is
def DumpBody : Prop := DumpIs @dump
theorem dumpBody_proven : DumpBody := dump_is
def DetectBody : Prop := DetectIs @detect
theorem detectBody_proven : DetectBody := detect_is
def LoadBody : Prop := LoadIs @load
theorem loadBody_proven : LoadBody := load_is
def LoadsBody : Prop := LoadsIs @loads
theorem loadsBody_proven : LoadsBody := loads_is

end ApiObj

def apiObjScope : String := "ApiObj.lean, ApiObjSpec.lean, ApiObjWrong.lean. Every object, cls, the options and hooks, fp, the document and what encode, iterencode, decode, read and write return included, is a value of any type, and every operation on one (attribute read, call, bool, len, an item, iter, next, format, isinstance) is any function of the state: it can raise any exception, change anything, and answer differently the next time. A subclass of str or bytes with its own startswith or decode is such an object. No step is assumed to succeed; x_unique proves that the statement fixes the function. A global of the module (JSONEncoder, JSONDecoder, _default_encoder, ...) is an object too. Not modelled: __context__. Difftest: json_api_diff.py."

def apiObjEntries : List Entry := [
  { id := "json-dumps-any", pyFile := "Lib/json/__init__.py", pyFns := ["dumps"]
    statement := "dumps(obj, ...), for every object, argument and state. The cached encoder is used when skipkeys is false, ensure_ascii, check_circular and allow_nan are true, cls, indent, separators and default are None, sort_keys is false and there is no other keyword; bool() of each is asked at most once, in this order, and no more after one has decided. Otherwise cls, JSONEncoder for None, is called with the eight options as they were given, each under its own name, and the other keywords. Then encode of the encoder is read and called with obj, and its result, of any type, is returned as it is. An exception of any step goes out as it is, and nothing runs after it."
    source := "Lib/json/__init__.py:184-241; dumps docstring", status := .proven
    prop := ``ApiObj.DumpsBody, thm := some ``ApiObj.dumpsBody_proven
    notes := apiObjScope ++ " Wrong functions refuted: sort_keys dropped, cls ignored, separators and default swapped, the other keywords dropped, a false separators taken for None, always a new encoder." },
  { id := "json-dump-any", pyFile := "Lib/json/__init__.py", pyFns := ["dump"]
    statement := "dump(obj, fp, ...), for every object, argument and state. The encoder is chosen and built as in json-dumps-any and its iterencode is called with obj. Then one iterator is made of the result, whatever iterable it is; for each chunk, fp.write is read and called with that chunk alone, before the next chunk is asked for; at the end of the iterator the result is None. An exception of the encoder, the iterator, the read of fp.write or a write is the outcome: the chunks before it have been written, and nothing after it is."
    source := "Lib/json/__init__.py:119-181; dump docstring", status := .proven
    prop := ``ApiObj.DumpBody, thm := some ``ApiObj.dumpBody_proven
    notes := apiObjScope ++ " The loop has fuel, any number, so the statement covers every number of chunks. Wrong functions refuted: fp.write read once before the loop, an exception of a write dropped, the whole text in one write, nothing written, skipkeys dropped." },
  { id := "json-detect-encoding-any", pyFile := "Lib/json/__init__.py", pyFns := ["detect_encoding"]
    statement := "detect_encoding(b), for every object b and state: b.startswith is read once and called with the two BOMs of UTF-32, then with those of UTF-16, then with that of UTF-8, and the first true answer gives utf-32, utf-16 or utf-8-sig; then len(b) and the truth of b[0], b[1], b[2] and b[3], each read only when it decides, give the name. An exception of any step is the outcome."
    source := "Lib/json/__init__.py:247-274", status := .proven
    prop := ``ApiObj.DetectBody, thm := some ``ApiObj.detectBody_proven
    notes := apiObjScope ++ " Wrong functions refuted: b[3] not looked at, the BOMs of UTF-16 before those of UTF-32, always utf-8, three bytes as two. json-detect-encoding-bytes has the result for bytes." },
  { id := "json-load-any", pyFile := "Lib/json/__init__.py", pyFns := ["load"]
    statement := "load(fp, ...), for every object, argument and state: fp.read is read and called once, without arguments, before anything else; then loads, the global, is called with what it returned and cls, object_hook, parse_float, parse_int, parse_constant, object_pairs_hook and array_hook, each under its own name and as it was given, None included, and the other keywords. Its result or exception is that of load."
    source := "Lib/json/__init__.py:277-310; load docstring", status := .proven
    prop := ``ApiObj.LoadBody, thm := some ``ApiObj.loadBody_proven
    notes := apiObjScope ++ " loads is a call that can do anything here; json-loads-any says what the real one does. Wrong functions refuted: cls dropped, fp itself as the document, read called twice, the other keywords dropped." },
  { id := "json-loads-any", pyFile := "Lib/json/__init__.py", pyFns := ["loads"]
    statement := "loads(s, ...), for every object, argument and state. A str for which s.startswith('\\ufeff') is true raises JSONDecodeError('Unexpected UTF-8 BOM (decode using utf-8-sig)', s, 0); any other str is the document. An object that is no str, bytes or bytearray is TypeError('the JSON object must be str, bytes or bytearray, not N') with N = s.__class__.__name__. For bytes and bytearray the document is s.decode(detect_encoding(s), 'surrogatepass'). With cls and all six hooks None and no other keyword the result is that of _default_decoder.decode(document); otherwise cls, JSONDecoder for None, is called with the other keywords and exactly the hooks that are not None, each under its own name, and the result is that of decode(document) of what it returns, of any type, as it is. An exception of any step goes out as it is, and nothing runs after it."
    source := "Lib/json/__init__.py:313-386; loads docstring", status := .proven
    prop := ``ApiObj.LoadsBody, thm := some ``ApiObj.loadsBody_proven
    notes := apiObjScope ++ " Wrong functions refuted: object_hook dropped, parse_int and parse_float swapped, cls ignored, always utf-8, no 'surrogatepass', the other keywords dropped. The codecs themselves are s.decode." },
  { id := "json-detect-encoding-bytes", pyFile := "Lib/json/__init__.py", pyFns := ["detect_encoding"]
    statement := "detect_encoding(b) for every bytes or bytearray b, which is what loads passes: a BOM of UTF-32 (00 00 FE FF or FF FE 00 00) is utf-32; else one of UTF-16 (FE FF or FF FE) is utf-16; else EF BB BF is utf-8-sig. Without a BOM, for four bytes or more: 00 00 is utf-32-be, 00 XX utf-16-be, XX 00 00 00 utf-32-le, XX 00 with a third or fourth byte that is not zero utf-16-le, and the rest utf-8; for two bytes: 00 -- is utf-16-be, XX 00 utf-16-le, and XX XX utf-8; and for 0, 1 or 3 bytes utf-8. Nothing raises."
    source := "Lib/json/__init__.py:247-274 and its comments; RFC 4627 section 3", status := .proven
    prop := ``ApiObj.DetectBytes, thm := some ``ApiObj.detectBytes_proven
    notes := "ApiObjLaws.lean. BytesLike is what startswith, len and an item in range of the two types do. A subclass that overrides one is in json-detect-encoding-any." },
  { id := "json-api-defaults", pyFile := "Lib/json/__init__.py", pyFns := ["dumps", "dump", "loads"]
    statement := "dumps(obj), dump(obj, fp) and loads(s) of a str without a BOM, with no option given or all at their defaults, are _default_encoder.encode(obj), the writes of _default_encoder.iterencode(obj) and _default_decoder.decode(s): no class is called."
    source := "Lib/json/__init__.py:119-121, :165-170, :184-186, :229-234, :313-315, :367-371", status := .proven
    prop := ``ApiObj.Defaults, thm := some ``ApiObj.defaults_proven
    notes := "ApiObjLaws.lean. The defaults of the signatures are dumpDefaults and loadDefaults; True and False are true and false." },
  { id := "json-api-unknown-keyword", pyFile := "Lib/json/__init__.py", pyFns := ["dumps", "dump", "loads"]
    statement := "Without cls, a keyword that is no parameter is a TypeError that names it: dumps and dump raise JSONEncoder.__init__() got an unexpected keyword argument 'k', and loads the same of JSONDecoder.__init__(), where strict is a parameter; the first such keyword of the call is named, with the hint of the interpreter if there is one. dump has written nothing."
    source := "Lib/json/__init__.py:174-177, :237-241, :386; Lib/json/encoder.py:105-107, decoder.py:296-298; Python/ceval.c, initialize_locals", status := .proven
    prop := ``ApiObj.UnknownKw, thm := some ``ApiObj.unknownKw_proven
    notes := "ApiObjLaws.lean. Hypotheses: the options have a truth value, s is a str without a BOM, and the two classes refuse keywords as the interpreter does (badKw, which the difftest compares with the real classes). self=, which has its own message, is in badKw." }
]

end PyLean.JsonMod
