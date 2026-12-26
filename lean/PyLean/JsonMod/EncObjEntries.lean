import PyLean.Registry
import PyLean.JsonMod.EncObjWrong

/-! Registry entries of `EncObj.lean`: the pure Python encoder of `Lib/json/encoder.py` on arbitrary objects. For each exact
statement `EncObjWrong.lean` proves that only the mirror satisfies it, and refutes wrong functions. -/

namespace PyLean.JsonMod

open PyLean.Registry

def encObjScope : String :=
  "The encoder, its attributes, the values, keys, containers and callbacks are arbitrary objects: attribute access, truth, isinstance, iteration, comparison, repr, format and default are each any function of the whole state, so any of them may raise anything or change the containers being encoded. A str with a lone surrogate and a str subclass are such objects too, not texts of the model. Out of scope: metaclasses (type(x).__name__ runs nothing), RecursionError and MemoryError. What c_make_encoder's result does is a parameter here. Difftest: json with fn = enceff."

def encObjEntries : List Entry := [
  { id := "json-encoder-init-any", pyFile := "Lib/json/encoder.py", pyFns := ["JSONEncoder.__init__"]
    statement := "JSONEncoder(...) stores skipkeys, ensure_ascii, check_circular, allow_nan, sort_keys and indent as the objects given, in this order. Then separators, if not None, is unpacked into exactly two items, stored as item_separator and key_separator: TypeError 'cannot unpack non-iterable T object', ValueError 'not enough values to unpack (expected 2, got n)' or 'too many values to unpack (expected 2)', with ', got n' for a longer list, tuple or dict, and nothing of the two is stored then. If separators is None and indent is not, item_separator is ','. If both are None neither is set, so the attributes of the class stay. default is set last and only when not None. The first exception ends it, with what was stored so far."
    source := "docstring of __init__; Lib/json/encoder.py:105-161; Python/ceval.c:2357-2459", status := .proven
    prop := ``EncObj.InitBody, thm := some ``EncObj.initBody_proven, notes := encObjScope },
  { id := "json-encoder-default-any", pyFile := "Lib/json/encoder.py", pyFns := ["JSONEncoder.default"]
    statement := "default(o) never returns. It reads o.__class__, then __name__ of that, and formats it; an exception of one of the three is the outcome. Else TypeError 'Object of type N is not JSON serializable', N the formatted name, which a __class__ property can make different from the name of the type."
    source := "docstring of default; Lib/json/encoder.py:163-183", status := .proven
    prop := ``EncObj.DefaultBody, thm := some ``EncObj.defaultBody_proven, notes := encObjScope },
  { id := "json-encoder-encode-any", pyFile := "Lib/json/encoder.py", pyFns := ["JSONEncoder.encode"]
    statement := "For a str, encode returns encode_basestring_ascii(o) or encode_basestring(o) by the truth of ensure_ascii, and does not call iterencode. For any other object it calls self.iterencode(o, _one_shot=True), which a subclass may override, and joins what that gives: the items of a list or tuple as they are (of a subclass, through its iterator), of any other object list(...) first. The first item that is not a str gives TypeError 'sequence item i: expected str instance, T found'. Every exception on the way is the outcome."
    source := "docstring of encode; Lib/json/encoder.py:185-205; Objects/abstract.c:2103-2129; Objects/unicodeobject.c:10020-10209", status := .proven
    prop := ``EncObj.EncodeBody, thm := some ``EncObj.encodeBody_proven
    notes := encObjScope ++ " iterencode is a parameter: its own body is json-encoder-iterencode-any." },
  { id := "json-encoder-iterencode-any", pyFile := "Lib/json/encoder.py", pyFns := ["JSONEncoder.iterencode"]
    statement := "iterencode reads the attributes in the order of the source, again for each use, and tests check_circular and ensure_ascii for truth. indent stays when it is None or a str, else it is ' ' * indent, whose exception is raised here. With a true _one_shot and a C encoder it returns c_make_encoder(...)(o, 0), else the generator _make_iterencode(...)(o, 0), not started; both get exactly the arguments of the source. The generator's floatstr gives NaN for what is unequal to itself, Infinity and -Infinity for what is equal to them, or, when allow_nan is false, ValueError 'Out of range float values are not JSON compliant: ' and repr(o); for any other object float.__repr__(o)."
    source := "docstring of iterencode; Lib/json/encoder.py:207-263", status := .proven
    prop := ``EncObj.IterencodeBody, thm := some ``EncObj.iterencodeBody_proven, notes := encObjScope },
  { id := "json-make-iterencode-any", pyFile := "Lib/json/encoder.py", pyFns := ["_make_iterencode"]
    statement := "The exact run of the generator for any arguments, object, level and consumer: each chunk in its order, and between two chunks whatever the consumer and the objects do, so also the chunks before an exception. In a list the opening bracket or the separator is one chunk with the text of a plain value, and a chunk of its own before a container or an object for default. In a dict the brace comes before the items are taken and sorted; the line break or separator, the key, the key separator and the value are chunks of their own. The line break is '\\n' + _indent * level, made once with the separator when _indent is not None; where that sum is None itself, a dict gives no line break before its first key, and no container makes one before its closing bracket. Keys and values are tested in the order of the source; a key of another type is skipped or gives TypeError 'keys must be str, int, float, bool or None, not N'. A container or object that is being encoded already gives ValueError 'Circular reference detected' when markers is not None. An exception from an item gets the note 'when serializing T item i' (repr of the key for a dict), one from what default returned 'when serializing T object', innermost first; GeneratorExit gets none; add_note is looked up on the exception before the text, and so the repr of the key, is made, and an exception of the lookup, the repr or the call takes its place; an exception of default itself or of a key gets only those of the containers around it. A StopIteration that leaves a generator is RuntimeError 'generator raised StopIteration'."
    source := "Lib/json/encoder.py:265-459; Python/intrinsics.c, stopiteration_error", status := .proven
    prop := ``EncObj.MakeBody, thm := some ``EncObj.makeBody_proven
    notes := encObjScope ++ " The generator is modelled with its consumer: a yield hands the chunk over, runs what the consumer does next and raises what it throws in. markers is empty or None at the start, as iterencode gives it. An iterator or default need not end, so the run has fuel; the statement is for every fuel, and running out is no Python outcome." }
]

end PyLean.JsonMod
