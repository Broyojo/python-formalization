import PyLean.Registry
import PyLean.JsonMod.DecObjWrong

/-! Registry entries of Lib/json/decoder.py: the bodies over any objects (DecObj*.lean). -/

namespace PyLean.JsonMod

open PyLean.Registry PyLean.JsonMod.DecObj

namespace DecObj

def JdeInitBody : Prop := JdeInitIs jdeInit
theorem jdeInitBody_proven : JdeInitBody := jdeInit_is
def JdeReduceBody : Prop := JdeReduceIs jdeReduce
theorem jdeReduceBody_proven : JdeReduceBody := jdeReduce_is
def JsonObjectBody : Prop := JsonObjectIs jsonObject ∧ DictLaw
theorem jsonObjectBody_proven : JsonObjectBody := ⟨jsonObject_is, dictLaw_proven⟩
def JsonArrayBody : Prop := JsonArrayIs jsonArray
theorem jsonArrayBody_proven : JsonArrayBody := jsonArray_is
def RawDecodeBody : Prop := RawDecodeIs rawDecode
theorem rawDecodeBody_proven : RawDecodeBody := rawDecode_is
def DecodeBody : Prop := DecodeIs decode
theorem decodeBody_proven : DecodeBody := decode_is
def DecoderInitBody : Prop := DecoderInitIs decoderInit
theorem decoderInitBody_proven : DecoderInitBody := decoderInit_is
def DecoderCall : Prop := BindLaw ∧ ConstantsLaw
theorem decoderCall_proven : DecoderCall := ⟨bindLaw_proven, constantsLaw_proven⟩

end DecObj

def decObjScope : String := "DecObj.lean, DecObjSpec.lean, DecObjWrong.lean. Every object, self, hooks, scan_once, message and position included, is a value of any type, and every operation on one (attribute read and store, call, bool, str, index, minus an int, %d) is any function of the state: it can raise any exception, StopIteration with any value included, change anything, and answer differently the next time. The statement leaves one function (the _unique theorem). Limits: the document is an exact str, the end that scan_once and scanstring give is an int, and the recursion limit and the __context__ of an exception are not modelled. Difftest difftest/json_obj_diff.py: scripted objects that log and raise, and JSONDecoder.decode with the pure-Python scanner and hooks that raise."

def decObjEntries : List Entry := [
  { id := "json-decode-error-init-any", pyFile := "Lib/json/decoder.py", pyFns := ["JSONDecodeError.__init__"]
    statement := "JSONDecodeError.__init__(self, msg, doc, pos): lineno is 1 and the newlines in doc[:pos]; colno is pos - j for the last newline j of doc[:pos], pos + 1 without one; the text is 'msg: line lineno column colno (char pos)', given to ValueError.__init__; then msg, doc, pos, lineno and colno are stored in that order, msg, doc and pos as they came. pos goes through the slice rules twice (None, an int, __index__, else TypeError), then pos - j (TypeError for None), and any step that raises ends it with nothing stored after it."
    source := "Lib/json/decoder.py:31-40", status := .proven
    prop := ``DecObj.JdeInitBody, thm := some ``DecObj.jdeInitBody_proven
    notes := decObjScope ++ " Wrong functions refuted: line and column always 1, newlines counted in the whole document, last newline of the whole document, None read as 0." },
  { id := "json-decode-error-text", pyFile := "Lib/json/decoder.py", pyFns := ["JSONDecodeError.__init__"]
    statement := "For a str message and an int position, negative and past the end included, at every int/str digit limit: the exact lineno, colno and text, with lineno and colno in decimal, and nothing raises."
    source := "JSONDecodeError docstring, Lib/json/decoder.py:19-29; Doc/library/json.rst, JSONDecodeError", status := .proven
    prop := ``DecObj.JdeText, thm := some ``DecObj.jdeText_proven
    notes := "DecObjLaws.lean. Type invariants: len(doc) <= PY_SSIZE_T_MAX, and |pos| <= 2**64, which holds for every position in a str; the limit is 0 or at least 640. A longer pos can meet the digit limit; json-decode-error-init-any has that ValueError." },
  { id := "json-decode-error-reduce-any", pyFile := "Lib/json/decoder.py", pyFns := ["JSONDecodeError.__reduce__"]
    statement := "JSONDecodeError.__reduce__(self) is (self.__class__, (self.msg, self.doc, self.pos)): four reads in that order, each of which can raise, and nothing else."
    source := "Lib/json/decoder.py:42-43", status := .proven
    prop := ``DecObj.JdeReduceBody, thm := some ``DecObj.jdeReduceBody_proven
    notes := decObjScope ++ " Wrong functions refuted: always the class JSONDecodeError, the text instead of msg, pos before doc." },
  { id := "json-decode-error-pickle", pyFile := "Lib/json/decoder.py", pyFns := ["JSONDecodeError.__reduce__", "JSONDecodeError.__init__"]
    statement := "After cls(msg, doc, pos), cls being JSONDecodeError or a subclass, __reduce__ gives cls and the arguments (msg, doc, pos), so calling the first with the second makes the same error again; an attribute msg, doc or pos stored since then is the one it gives."
    source := "invariant: pickle support, Lib/json/decoder.py:31-43", status := .proven
    prop := ``DecObj.ReduceLaw, thm := some ``DecObj.reduceLaw_proven
    notes := "DecObjLaws.lean. For an instance with plain attributes: what is stored is what is read, and ValueError.__init__ changes no attribute. json-decode-error-reduce-any has any attribute access." },
  { id := "json-decoder-object-any", pyFile := "Lib/json/decoder.py", pyFns := ["JSONObject"]
    statement := "JSONObject((s, end), strict, scan_once, object_hook, object_pairs_hook): every branch, message and position of the body, for every int end. scan_once is called at the place of each value; its StopIteration(v), v being any object, None included, becomes what JSONDecodeError('Expecting value', s, v) gives, from None; every other exception, and a StopIteration of the hook of this object itself, goes out as it is. object_pairs_hook gets the list of the pairs in document order, whatever object_hook is; else object_hook gets the dict. In the dict a repeated key has its last value at its first place."
    source := "Lib/json/decoder.py:137-219; Doc/library/json.rst, repeated names", status := .proven
    prop := ``DecObj.JsonObjectBody, thm := some ``DecObj.jsonObjectBody_proven
    notes := decObjScope ++ " memo makes equal keys one object, which is not modelled: keys are str values here. scanstring is the global, C or Python, as any function. Wrong functions refuted: StopIteration without a value read as position 0, object_hook before object_pairs_hook, the hook's own StopIteration caught, no from None." },
  { id := "json-decoder-array-any", pyFile := "Lib/json/decoder.py", pyFns := ["JSONArray"]
    statement := "JSONArray((s, end), scan_once, array_hook): every branch, message and position of the body, for every int end. A StopIteration(v) of scan_once, v being any object, None included, becomes what JSONDecodeError('Expecting value', s, v) gives, from None; every other exception, and a StopIteration of array_hook called for this array, goes out as it is. array_hook gets the list, the empty one too."
    source := "Lib/json/decoder.py:221-263", status := .proven
    prop := ``DecObj.JsonArrayBody, thm := some ``DecObj.jsonArrayBody_proven
    notes := decObjScope ++ " Wrong functions refuted: the error at the start of the element instead of the value of the StopIteration, no call of the hook for [], the hook's own StopIteration caught." },
  { id := "json-decoder-steps", pyFile := "Lib/json/decoder.py", pyFns := ["JSONObject", "JSONArray"]
    statement := "Between tokens at a position inside s: white space is skipped to the first character i that is none. After an element, ']' at i ends the array, ',' leads to the next element at the first character that is no white space, or is 'Illegal trailing comma before end of array' at the comma when that is ']', and anything else is \"Expecting ',' delimiter\" at i. After a value of an object the same holds with '}' and an opening quote, with 'Expecting property name enclosed in double quotes' where the quote is missing. After a key, ':' leads to the value and anything else is \"Expecting ':' delimiter\" at i."
    source := "RFC 8259 sections 2, 4 and 5; Lib/json/decoder.py:170-184, :191-212, :240-259", status := .proven
    prop := ``DecObj.StepLaw, thm := some ``DecObj.stepLaw_proven
    notes := "DecObjLaws.lean. It says in positions what the slices, the s[end] with IndexError and the matches of json-decoder-object-any and json-decoder-array-any do. len(s) < PY_SSIZE_T_MAX is a type invariant: no str is longer in memory." },
  { id := "json-decoder-any-ends", pyFile := "Lib/json/decoder.py", pyFns := ["JSONObject", "JSONArray"]
    statement := "JSONObject and JSONArray end on every document, for every start inside it and every hook, when scan_once and scanstring give an end between their start and len(s): the loops run at most len(s) times."
    source := "invariant: no hang", status := .proven
    prop := ``DecObj.Ends, thm := some ``DecObj.ends_proven
    notes := "DecObjLaws.lean. Exn.fuel, the outcome of a model loop without fuel, never shows with fuel len(s) + 1. A scan_once that goes back can make the real loop endless." },
  { id := "json-decoder-stop", pyFile := "Lib/json/decoder.py", pyFns := ["JSONObject", "JSONArray", "JSONDecoder.raw_decode"]
    statement := "A StopIteration without a value that scan_once lets out, as from a hook that calls next() on an exhausted iterator, is no JSONDecodeError: raw_decode, JSONArray and JSONObject raise TypeError(\"unsupported operand type(s) for -: 'NoneType' and 'int'\"). With a value v they do what JSONDecodeError('Expecting value', s, v) from None does."
    source := "Lib/json/decoder.py:188-189, :237-238, :375-376, with :33", status := .proven
    prop := ``DecObj.StopLaw, thm := some ``DecObj.stopLaw_proven
    notes := "DecObjLaws.lean. The three handlers are for the StopIteration(idx) of the scanner; a hook that raises StopIteration has no documented result." },
  { id := "json-decoder-raw-decode-any", pyFile := "Lib/json/decoder.py", pyFns := ["JSONDecoder.raw_decode"]
    statement := "JSONDecoder.raw_decode(self, s, idx=0): self.scan_once is read and called with s and idx as given (0 when left out), and its result is unpacked into the pair that is returned; a StopIteration(v) of any of these, v being any object, None included, becomes what JSONDecodeError('Expecting value', s, v) gives, from None; every other exception goes out as it is."
    source := "Lib/json/decoder.py:364-377", status := .proven
    prop := ``DecObj.RawDecodeBody, thm := some ``DecObj.rawDecodeBody_proven
    notes := decObjScope ++ " Wrong functions refuted: StopIteration not caught, the error at idx, idx ignored." },
  { id := "json-decoder-decode-any", pyFile := "Lib/json/decoder.py", pyFns := ["JSONDecoder.decode"]
    statement := "JSONDecoder.decode(self, s): self.raw_decode, an override included, is called with s and idx, the first position that is no space, tab, line feed or carriage return; its result is unpacked into obj and end; from end (0 when negative, len(s) when past the end) white space is skipped to j; obj is returned when j is len(s), and else JSONDecodeError('Extra data', s, j) is raised. An end that is no index is a TypeError and one beyond Py_ssize_t an OverflowError; every exception of raw_decode goes out as it is."
    source := "Lib/json/decoder.py:353-362", status := .proven
    prop := ``DecObj.DecodeBody, thm := some ``DecObj.decodeBody_proven
    notes := decObjScope ++ " Wrong functions refuted: trailing text ignored, white space before the value not skipped, white space after it not skipped." },
  { id := "json-decoder-init-any", pyFile := "Lib/json/decoder.py", pyFns := ["JSONDecoder.__init__"]
    statement := "JSONDecoder.__init__(self, *, ...): the stores of the body in their order. object_hook, strict, object_pairs_hook and array_hook are stored as given; parse_float, parse_int and parse_constant are stored when bool() of them is true, else float, int and _CONSTANTS.__getitem__; then parse_object, parse_array, parse_string, a new dict as memo, and scan_once, what scanner.make_scanner(self) returns. A bool() or a store that raises, or a make_scanner that does, ends it there."
    source := "Lib/json/decoder.py:339-350", status := .proven
    prop := ``DecObj.DecoderInitBody, thm := some ``DecObj.decoderInitBody_proven
    notes := decObjScope ++ " Wrong functions refuted: strict ignored, the parse_* arguments ignored, a bool() that raises read as true, array_hook not stored." },
  { id := "json-decoder-init-attributes", pyFile := "Lib/json/decoder.py", pyFns := ["JSONDecoder.__init__"]
    statement := "Every attribute of a new decoder: the argument itself for object_hook, object_pairs_hook, array_hook and strict (strict=False stays False), and for a true parse_float, parse_int or parse_constant; None, True, float, int and _CONSTANTS.__getitem__ for one left out, and the last three for a false one."
    source := "JSONDecoder.__init__ docstring, Lib/json/decoder.py:299-338", status := .proven
    prop := ``DecObj.DecoderInitLaw, thm := some ``DecObj.decoderInitLaw_proven
    notes := "DecObjLaws.lean. For a decoder with plain attributes, where bool() of the arguments answers and make_scanner returns; json-decoder-init-any has the other cases." },
  { id := "json-decoder-init-call", pyFile := "Lib/json/decoder.py", pyFns := ["JSONDecoder.__init__"]
    statement := "JSONDecoder(*args, **kws): each of the seven keywords goes to its parameter; the first keyword of another name is a TypeError that names it; any positional argument is a TypeError. The default parse_constant gives a nan for 'NaN', inf for 'Infinity', -inf for '-Infinity' and KeyError for every other str."
    source := "Lib/json/decoder.py:296-298, :46-50 and :15-17; Doc/library/json.rst, JSONDecoder", status := .proven
    prop := ``DecObj.DecoderCall, thm := some ``DecObj.decoderCall_proven
    notes := "DecObj.lean bindInit (Python/ceval.c:1616-1671, :1802-1897), constants. The hint 'Did you mean' of the TypeError is any function of the name. Difftest obj.init and obj.const." }
]

end PyLean.JsonMod
