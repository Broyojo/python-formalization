import PyLean.Registry
import PyLean.CoreLibs.Reprlib.Rows
import PyLean.CoreLibs.Reprlib.Law
import PyLean.CoreLibs.Reprlib.Recur

/-! Registry for Lib/reprlib.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.Reprlib

open PyLean.Registry

private def limits : String :=
  "Every operation on an object, and self.repr1, self.repr_instance and the methods repr_<name> of a subclass, may change the state and the limits of the instance, raise and call back. Scope limits: the limits are ints, fillvalue is a str, and the methods return str, as documented; indent is None, a str, an int, or an object for which `',\\n' + n * indent` is a TypeError; a subclass does not replace _join and _repr_iterable; RecursionError and MemoryError. difftest/corelibs_reprlib_diff.py runs scripted objects."

def entries : List Entry := [
  { id := "reprlib-repr", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr"]
    statement := "self.repr1(x, self.maxlevel), the limit being read first: its text or its exception. Three wrong functions are refuted (level 0, another limit, one level less). Exact."
    source := "Lib/reprlib.py:70-71", status := .proven
    prop := ``ReprRow, thm := some ``reprRow_proven, notes := limits },
  { id := "reprlib-repr1", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr1"]
    statement := "The name of the type, with its words joined by '_' if there is a space in it, is looked up as the attribute repr_<name> of the instance, whose exception passes on. If there is a true one and the name is not one of the nine of Repr._lookup, it is called with x and the level. If the name is one of the nine, the module of the type, read after the attribute, must be the one listed there; else, and if there is no such method, repr_instance(x, level) is called. Four wrong functions are refuted (the module not looked at; spaces kept; methods of a subclass not found; always repr_instance). Exact."
    source := "Lib/reprlib.py:39-49,73-91", status := .proven
    prop := ``Repr1Row, thm := some ``repr1Row_proven, notes := limits },
  { id := "reprlib-join", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr._join"]
    statement := "Without an indent, the pieces with ', ' between them. With one, '' for no pieces; ValueError 'Repr.indent cannot be negative int (was n)' for a negative int; an int n stands for n spaces; TypeError 'Repr.indent must be a str, int or None, not <type>' for another type. For a str: the separator, ',\\n' and maxlevel - level + 1 indents, before each piece and after the last, less the first comma and less as many characters at the end as the indent has. Four wrong functions are refuted (one line; no last comma; one level deeper; a negative indent allowed). Exact."
    source := "Lib/reprlib.py:93-111", status := .proven
    prop := ``JoinRow, thm := some ``joinRow_proven, notes := limits },
  { id := "reprlib-iterable", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr._repr_iterable"]
    statement := "len(x) first. At a level up to 0 a length that is not 0 gives left + fillvalue + right, and x is not iterated. Else islice(x, maxiter), whose ValueErrors for a limit below 0 or above sys.maxsize come before iter(x); each item is made into its text by self.repr1(item, level - 1) before the next is asked for, and after maxiter items none is; then the fill value if the length is above the limit; then _join; `trail` before `right` if the length is 1 and there is no indent. The first exception ends the call. Four wrong functions are refuted (no trail; an item more; level 0 not kept; the same level for the items). Exact."
    source := "Lib/reprlib.py:113-126", status := .proven
    prop := ``IterableRow, thm := some ``iterableRow_proven, notes := limits },
  { id := "reprlib-tuple", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_tuple"]
    statement := "_repr_iterable with '(', ')', maxtuple, read first, and ',' as the trail. Five wrong functions are refuted (maxlist; no trail; the same level for items; the fill value in an empty one; no mark for more items). Exact."
    source := "Lib/reprlib.py:113-129", status := .proven
    prop := ``TupleRow, thm := some ``tupleRow_proven, notes := limits },
  { id := "reprlib-list", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_list"]
    statement := "_repr_iterable with '[', ']' and maxlist, read first. Five wrong functions are refuted (maxtuple; a trail; the same level for items; the fill value in an empty one; no mark for more items). Exact."
    source := "Lib/reprlib.py:113-132", status := .proven
    prop := ``ListRow, thm := some ``listRow_proven, notes := limits },
  { id := "reprlib-array", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_array"]
    statement := "The truth of x, then x.typecode c: array('c') if false; else _repr_iterable with \"array('c', [\", '])' and maxarray. The first exception ends the call. Three wrong functions are refuted (no test for an empty one; no typecode; maxlist). Exact."
    source := "Lib/reprlib.py:113-126,134-138", status := .proven
    prop := ``ArrayRow, thm := some ``arrayRow_proven, notes := limits },
  { id := "reprlib-set", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_set"]
    statement := "The truth of x: 'set()' if false; else _repr_iterable of _possibly_sorted(x) with '{', '}' and maxset, read after the sorting. The first exception ends the call. Four wrong functions are refuted (not sorted; '{}' for an empty one; maxfrozenset; repr_frozenset). Exact."
    source := "Lib/reprlib.py:113-126,140-144,220-227", status := .proven
    prop := ``SetRow, thm := some ``setRow_proven, notes := limits },
  { id := "reprlib-frozenset", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_frozenset"]
    statement := "The truth of x: 'frozenset()' if false; else _repr_iterable of _possibly_sorted(x) with 'frozenset({', '})' and maxfrozenset, read after the sorting. The first exception ends the call. Four wrong functions are refuted (not sorted; 'frozenset({})' for an empty one; maxset; repr_set). Exact."
    source := "Lib/reprlib.py:113-126,146-151,220-227", status := .proven
    prop := ``FrozensetRow, thm := some ``frozensetRow_proven, notes := limits },
  { id := "reprlib-deque", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_deque"]
    statement := "_repr_iterable with 'deque([', '])' and maxdeque, read first. Four wrong functions are refuted (maxlist; repr_list; the same level for items; the fill value in an empty one). Exact."
    source := "Lib/reprlib.py:113-126,153-154", status := .proven
    prop := ``DequeRow, thm := some ``dequeRow_proven, notes := limits },
  { id := "reprlib-dict", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_dict"]
    statement := "len(x) first: '{}' for 0; '{' + fillvalue + '}' at a level up to 0. Else islice(_possibly_sorted(x), maxdict); for each key in turn the text of the key by self.repr1 one level down, then x[key], then its text, as 'key: value'; the fill value if the length is above maxdict, which is read again; _join, in braces. The first exception ends the call. Four wrong functions are refuted (maxlist; ':' without a space; not sorted; value before key). Exact."
    source := "Lib/reprlib.py:156-172", status := .proven
    prop := ``DictRow, thm := some ``dictRow_proven, notes := limits },
  { id := "reprlib-str", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_str"]
    statement := "For an exact str x and any maxstring m: the repr of x[:m] if it has at most m characters; else, with i = max(0, (m-3)//2) and j = max(0, m-3-i), the repr of x[:i] + x[len(x)-j:], of which the first i characters, the fill value and s[len(s)-j:] are the result, where a negative index counts from the end. Three wrong functions are refuted (the repr of the whole text cut; the text cut and then its repr; the first characters only). Exact."
    source := "Lib/reprlib.py:174-181", status := .proven
    prop := ``StrRow, thm := some ``strRow_proven, notes := limits },
  { id := "reprlib-int", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_int"]
    statement := "For an exact int x: if sys.get_int_max_str_digits() is not 0 and x has more digits, '<int instance with roughly k digits (limit at max) at 0x...>' with k = 1 + int(math.log10(abs(x))) and id(x) in hexadecimal; else the decimal text, cut in the middle to maxlong as in repr_instance if it is longer. Four wrong functions are refuted (no limit on digits; another limit; the sign lost; the sign counted as a digit). Exact."
    source := "Lib/reprlib.py:183-204", status := .proven
    prop := ``IntRow, thm := some ``intRow_proven, notes := limits },
  { id := "reprlib-instance", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_instance"]
    statement := "builtins.repr(x). An Exception gives '<name instance at 0x...>' with x.__class__.__name__, whose own exception passes on, and id(x) in hexadecimal; any other exception passes on. A text longer than maxother is cut to its first i = max(0, (m-3)//2) characters, the fill value and its last j = max(0, m-3-i). maxother is read after the call. Four wrong functions are refuted (an exception passes; KeyboardInterrupt caught; not cut; the larger half on the left). Exact."
    source := "Lib/reprlib.py:206-217", status := .proven
    prop := ``InstanceRow, thm := some ``instanceRow_proven, notes := limits },
  { id := "reprlib-possibly-sorted", pyFile := "Lib/reprlib.py"
    pyFns := ["_possibly_sorted"]
    statement := "sorted(x); if it raises an Exception, list(x) in the state that is left, with its own exception; any other exception passes on. Three wrong functions are refuted (sorted alone; list alone; every exception caught). Exact."
    source := "Lib/reprlib.py:220-227", status := .proven
    prop := ``SortedRow, thm := some ``sortedRow_proven, notes := limits },
  { id := "reprlib-init", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.__init__"]
    statement := "The thirteen attributes are set in the order of the source, each to the keyword argument or else to its default: maxlevel, maxtuple, maxlist 6, maxarray 5, maxdict 4, maxset, maxfrozenset, maxdeque 6, maxstring 30, maxlong 40, maxother 30, fillvalue '...', indent None. A setattr that raises, as in a subclass, ends the call. Values are any objects. Three wrong functions are refuted (arguments ignored; every number 6; only the given ones set). Exact."
    source := "Lib/reprlib.py:51-68", status := .proven
    prop := ``InitRow, thm := some ``initRow_proven, notes := limits },
  { id := "reprlib-recursive-repr", pyFile := "Lib/reprlib.py"
    pyFns := ["recursive_repr"]
    statement := "The three functions as objects with an identity. recursive_repr(fillvalue) returns a new decorating_function. Calling that on a user function makes a new, empty repr_running and a new wrapper over it; __module__, __doc__, __name__, __qualname__, __annotate__ (default None) and __type_params__ (default ()) are each read from the user function and set on the wrapper before the next, then __wrapped__; the first exception ends the call; else the wrapper is returned. Calling the wrapper gives the fill value at once if (id(self), get_ident()) is in its own set; else the user function is called with the pair added, in the end, after a value or an exception, the pair is taken out, and that outcome passed on. Ten wrong versions are refuted (recursive_repr returns None; the decorator returns the user function, or None; one set for all; no default; no __wrapped__; no __doc__; no guard; the thread ignored; the pair kept after an exception). Exact."
    source := "Lib/reprlib.py:9-36", status := .proven
    prop := ``Recur.RecursiveRow, thm := some ``Recur.recursiveRow_proven
    notes := "Reading and setting attributes, the user function and any other call may change the state, the heap included, and raise. Scope limits: RecursionError and MemoryError; get_ident and id do not raise. difftest/corelibs_reprlib_diff.py." },
  { id := "reprlib-own-set-law", pyFile := "Lib/reprlib.py"
    pyFns := ["recursive_repr"]
    statement := "Each decoration for itself: recursive_repr(a)(f) and recursive_repr(b)(g) return two different new functions, wrappers around f with the fill value a and around g with b, with two different, new and empty sets. So while f runs for an object x, the wrapper of f gives a for x, and the wrapper of g does call g(x)."
    source := "Lib/reprlib.py:12-36; docs: reprlib.recursive_repr", status := .proven
    prop := ``Recur.OwnSetLaw, thm := some ``Recur.ownSetLaw_proven
    notes := "Hypothesis: reading attributes of the user functions and setting them on the wrappers does not raise and does not decorate or call other functions, as for functions. The entry reprlib-recursive-repr has no such hypothesis." },
  { id := "reprlib-container-law", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr._repr_iterable"]
    statement := "What the limits mean, without an indent: for an x whose len is the number of the items its iterator gives, and any text g(e) of an item one level down, the result for a limit 0 <= m < 2**63 is left + fillvalue + right for a level up to 0 and an x that is not empty; else left, the texts of the first m items in order with the fill value after them if there are more than m, all with ', ' between them, the trail if there is one item, and right."
    source := "Lib/reprlib.py:93-126; docs: reprlib, Repr.maxlevel, maxlist", status := .proven
    prop := ``ContainerLaw, thm := some ``containerLaw_proven
    notes := "Hypotheses: repr1 of the items does not raise and leaves the state, fillvalue and indent do not change during the call. The entries of the functions have none of them. " ++ limits },
  { id := "reprlib-indent-law", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr._join"]
    statement := "The documented layout: with a str as indent, or an int n for n spaces, at least one piece and a level up to maxlevel, the text is a newline, then for each piece k + 1 indents, the piece, a comma and a newline, then k indents, for the closing bracket, where k = maxlevel - level."
    source := "Lib/reprlib.py:93-111; docs: reprlib, Repr.indent", status := .proven
    prop := ``IndentLaw, thm := some ``indentLaw_proven, notes := limits },
  { id := "reprlib-length-law", pyFile := "Lib/reprlib.py"
    pyFns := ["Repr.repr_str", "Repr.repr_int", "Repr.repr_instance"]
    statement := "The documented limit on characters: with a fill value of at most three characters, the text of repr_str, of repr_int unless the int has too many digits, and of repr_instance unless repr raises, has at most max(limit, 3) characters; and a repr that is within the limit is given whole (for a str, one that is itself within it)."
    source := "Lib/reprlib.py:174-217; docs: reprlib, Repr.maxlong, maxstring, maxother", status := .proven
    prop := ``LengthLaw, thm := some ``lengthLaw_proven, notes := limits },
  { id := "reprlib-guard-law", pyFile := "Lib/reprlib.py"
    pyFns := ["recursive_repr"]
    statement := "The guard: while the user function runs for an object in a thread, the wrapper for the same object in that thread gives the fill value, runs nothing and changes nothing, so a repr that makes h(r) of its own repr r gives h(fillvalue); for another object or in another thread it runs the user function; and if the user function leaves the set of running pairs as it was, so does the wrapper, after an exception too."
    source := "Lib/reprlib.py:12-23; docs: reprlib.recursive_repr", status := .proven
    prop := ``GuardLaw, thm := some ``guardLaw_proven
    notes := "Two live objects have different ids. A function reaches the pairs only through wrappers, and so leaves them as they were. " ++ limits }
]

end PyLean.CoreLibs.Reprlib
