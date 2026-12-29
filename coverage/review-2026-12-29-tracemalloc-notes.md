# Review of Lib/tracemalloc.py, 69 rows (lean/PyLean/TextLibs/Tm)
65 FAITHFUL, 4 HOLLOW: _format_size, Traceback.__getitem__, _Traces.__getitem__, Snapshot._group_by.

## One defect in a shared definition: the truth of a float
V.tru (Ut/Base.lean:39-44) has no case for fltV (Tm/Base.lean:12), so 0.0 counts as true. Marked HOLLOW only for
_format_size, whose entry itself makes a float a value. The other entries say "None, a bool, an int and a text are
values, other objects are known by identity": read so, a float is asked for its truth and the laws hold. But
difftest/textlibs_tracemalloc.py sends every float as fltV, and under that reading these laws are false for 0.0 too:
- Traceback.format(None, 0.0) (law: reversed; run on 3.15.2: not reversed)
- Snapshot._group_by('traceback', 0.0) (law: ValueError; run: groups)
- inclusive=0.0 or all_frames=0.0: Filter._match_frame, _match_traceback, _match, DomainFilter._match, filter_traces
- an outside answer 0.0: Statistic/StatisticDiff.__eq__ (==), _filter_trace (_match), dump and load (__exit__)
Mend V.tru (or Truth) for fltV and all are right, or add to tmFrame: "A float is a value only as size of _format_size()
and as the quotient given to it; elsewhere it is an object whose truth is asked."
The generator never gives a float outside bytes_(), so 100% says nothing here. Add 0.0 and 1.5 to some() and boolish().

## Limits that the English lacks
- tracemalloc-traceback, tracemalloc-trace: "An index that is no int, bool, None, text, tuple, list or slice is out of
  scope." (or state the TypeError; the limit now names only one with __index__). index() of the difftest has no float,
  bytes, dict or object.
- tracemalloc-group-by: "A key_type that is an instance of a subclass of tuple is out of scope for the second ValueError,
  where % takes its members." utFrame says that % does so, the law does not.
- tracemalloc-group-by: "A float in a key is equal to one with the same bits only" (0.0 and -0.0, 1 and 1.0, nan differ).
- tracemalloc-snapshot: "The answer of statistics() and compare_to() is the list object on which sort() was called; what
  it holds afterwards is not stated." Without it, compare_to with a list value (newV, as the law of
  _compare_grouped_stats gives it) reads as if the answer still had the unsorted members.
- tracemalloc-format-size: "bytes, a dict and a set as size are out of scope too" (CPython: TypeError of abs()).

## The authors' first limit, weighed
statistics() and compare_to() fix the sort call with reverse=True and the right key, on the list that is given back.
No sort, no reverse, another key: all fail. The keys have laws of their own. What stays open is list.sort alone. FAITHFUL.
== and < of plain tuples of ints and texts are stated nowhere in this file except as keys of _group_by (SameKey).

## Not checked line by line
Proof scripts; Hs.With (read, not traced for each exit); Binary64 (ofRat, div, toRat); numT's 4300-digit limit;
cutUtf8; the bodies of the wrong functions (read about half); Diff.lean's decoding. No Lean and no difftest was run.
About 150 results of the statements were run on 3.15.2 (scripts t.py and u.py in this directory).
