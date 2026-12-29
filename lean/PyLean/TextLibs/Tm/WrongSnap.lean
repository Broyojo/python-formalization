import PyLean.TextLibs.Tm.Snap
import PyLean.TextLibs.Tm.WrongFilters

/-! Lib/tracemalloc.py: the laws of Tm/Snap.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)

/-- Two traces of the same line and one of another line of the same file -/
def t1 : V := V.list [.int 0, .int 10, V.list [V.list [st "f", .int 1], V.list [st "g", .int 2]], .int 2]
def t2 : V := V.list [.int 0, .int 20, V.list [V.list [st "f", .int 3]], .int 1]
def gA : List (String × A) := [("traces", o 20), ("_traces", .ok (V.list [t1, t2, t1])), ("traceback_limit", .ok (.int 9)), ("size", .ok (.int 10)), ("count", .ok (.int 1)), ("inclusive", yes)]
/-- The Tracebacks are 30, 31, … with the hash 5, and are not equal; the Statistics are 40, 41, … -/
def gW (l : List (String × A) := []) (r : List (String × List A) := []) : World := slW (l ++ gA) (r ++ [("Traceback", [o 30, o 31, o 32, o 33]), ("Statistic", [o 40, o 41, o 42, o 43]), ("hash", [.ok (.int 5)]), ("==", [no]), ("_match", [yes]), ("_filter_trace", [yes, no, yes]), ("isinstance", [yes]), ("copy", [o 50]),
  ("_group_by", [o 60, o 61]), ("values", [o 62]), ("list", [o 63]), ("_compare_grouped_stats", [o 64]), ("is_tracing", [yes]), ("_get_traces", [o 65]), ("get_traceback_limit", [.ok (.int 1)]), ("open", [o 70]), ("__enter__", [o 71]), ("__exit__", [no]), ("pickle.load", [o 72])])
def gb (key : V) (cum : V := .bool false) : Kinds × V × V × V := (k0, me1, key, cum)
def two3 : V := V.list [.obj 5, .obj 6]

def SnapInitL (p : V × V × V → M V) : Prop := Obeys SnapInitAt p
theorem snapInit_wrong {p : V × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (snapInit a w s0)) : ¬SnapInitL p := not_obeys (f := snapInit) (fun _ _ _ _ => snapInit_iff) [] a w s0 d
theorem snapInit_wrong1 : ¬SnapInitL (fun a => noSet "traces" (snapInit a)) := snapInit_wrong (me1, t1, .int 5) (aW) (by decide +kernel)
theorem snapInit_wrong2 : ¬SnapInitL (fun a => noSet "traceback_limit" (snapInit a)) := snapInit_wrong (me1, t1, .int 5) (aW) (by decide +kernel)
/-- The object is given. -/
theorem snapInit_wrong3 : ¬SnapInitL (fun a => onAnswer (fun _ => a.1) (snapInit a)) := snapInit_wrong (me1, t1, .int 5) (aW) (by decide +kernel)
theorem snapInit_wrong4 : ¬SnapInitL (fun a => passes "AttributeError" (snapInit a)) := snapInit_wrong (me1, t1, .int 5) (aW [] [("setattr", [oops "AttributeError"])]) (by decide +kernel)
/-- The traces themselves -/
theorem snapInit_wrong5 : ¬SnapInitL (fun a => initA a.1 [("traces", a.2.1), ("traceback_limit", a.2.2)]) := snapInit_wrong (me1, t1, .int 5) (gW) (by decide +kernel)

def DumpL (p : V × V → M V) : Prop := Obeys DumpAt p
theorem dump_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (dump a w s0)) : ¬DumpL p := not_obeys (f := dump) (fun _ _ _ _ => dump_iff) [] a w s0 d
/-- Text mode -/
theorem dump_wrong1 : ¬DumpL (fun a => do let cm ← call "open" [a.2, st "w"]; fun w s => comes (Hs.withM cm (fun fp => do let _ ← call "pickle.dump" [a.1, fp, cls "pickle.HIGHEST_PROTOCOL"]; return .none) w s)) := dump_wrong (me1, st "n") (gW) (by decide +kernel)
/-- The default protocol -/
theorem dump_wrong2 : ¬DumpL (fun a => reArg "pickle.dump" (fun l => l.take 2) (dump a)) := dump_wrong (me1, st "n") (gW) (by decide +kernel)
theorem dump_wrong3 : ¬DumpL (fun a => passes "ValueError" (dump a)) := dump_wrong (me1, st "n") (gW [] [("pickle.dump", [oops "ValueError"])]) (by decide +kernel)
/-- The file is not closed. -/
theorem dump_wrong4 : ¬DumpL (fun a => do let f ← call "open" [a.2, st "wb"]; let f ← call "__enter__" [f]; let _ ← call "pickle.dump" [a.1, f, cls "pickle.HIGHEST_PROTOCOL"]; return .none) := dump_wrong (me1, st "n") (gW) (by decide +kernel)
/-- A true answer of __exit__ is not heeded. -/
theorem dump_wrong5 : ¬DumpL (fun a => do let r ← dump a; if r = .none then raise (valueX (cs "x")) else return r) := dump_wrong (me1, st "n") (gW [] [("pickle.dump", [oops "ValueError"]), ("__exit__", [yes])]) (by decide +kernel)

def LoadL (p : V → M V) : Prop := Obeys LoadAt p
theorem load_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (load a w s0)) : ¬LoadL p := not_obeys (f := load) (fun _ _ _ _ => load_iff) [] a w s0 d
theorem load_wrong1 : ¬LoadL (fun f => onAnswer (fun _ => .none) (load f)) := load_wrong (st "n") (gW) (by decide +kernel)
/-- Text mode -/
theorem load_wrong2 : ¬LoadL (fun f => do let cm ← call "open" [f, st "r"]; fun w s => comes (Hs.withM cm (fun fp => call "pickle.load" [fp]) w s)) := load_wrong (st "n") (gW) (by decide +kernel)
/-- The file is not closed. -/
theorem load_wrong3 : ¬LoadL (fun f => do let f ← call "open" [f, st "rb"]; let f ← call "__enter__" [f]; call "pickle.load" [f]) := load_wrong (st "n") (gW) (by decide +kernel)
theorem load_wrong4 : ¬LoadL (fun f => passes "EOFError" (load f)) := load_wrong (st "n") (gW [] [("pickle.load", [oops "EOFError"])]) (by decide +kernel)

def FilterTraceL (p : V × V × V × V → M V) : Prop := Obeys FilterTraceAt p
theorem filterTrace_wrong {p : V × V × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (filterTrace a w s0)) : ¬FilterTraceL p := not_obeys (f := filterTrace) (fun _ _ _ _ => filterTrace_iff) [] a w s0 d
/-- The filters to include are left out. -/
theorem filterTrace_wrong1 : ¬FilterTraceL (fun a => filterTrace (a.1, .nil, a.2.2)) := filterTrace_wrong (me1, two3, .nil, t1) (gW [] [("_match", [no])]) (by decide +kernel)
/-- Those to exclude are left out. -/
theorem filterTrace_wrong2 : ¬FilterTraceL (fun a => filterTrace (a.1, a.2.1, .nil, a.2.2.2)) := filterTrace_wrong (me1, .nil, two3, t1) (gW [] [("_match", [no])]) (by decide +kernel)
/-- No filter to include keeps nothing. -/
theorem filterTrace_wrong3 : ¬FilterTraceL (fun a => do if (← anyOf (hitOf a.2.2.2) (← iterM a.2.1)) = true then exclM a.2.2.1 a.2.2.2 else return .bool false) := filterTrace_wrong (me1, .nil, .nil, t1) (gW) (by decide +kernel)
/-- All must match. -/
theorem filterTrace_wrong4 : ¬FilterTraceL (fun a => do let l ← iterM a.2.1; if (← anyOf (missOf a.2.2.2) l) = true then return .bool false else exclM a.2.2.1 a.2.2.2) := filterTrace_wrong (me1, two3, .nil, t1) (gW [] [("_match", [no, yes])]) (by decide +kernel)
/-- One of those to exclude is enough. -/
theorem filterTrace_wrong5 : ¬FilterTraceL (fun a => do if (← anyOf (hitOf a.2.2.2) (← iterM a.2.2.1)) = true then return .bool true else return .bool false) := filterTrace_wrong (me1, .nil, two3, t1) (gW [] [("_match", [yes, no])]) (by decide +kernel)
theorem filterTrace_wrong6 : ¬FilterTraceL (fun a => passes "RuntimeError" (filterTrace a)) := filterTrace_wrong (me1, two3, .nil, t1) (gW [] [("_match", [oops "StopIteration"])]) (by decide +kernel)

def FilterTracesL (p : Kinds × V × V → M V) : Prop := Obeys FilterTracesAt p
theorem filterTraces_wrong {p : Kinds × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (filterTraces a w s0)) : ¬FilterTracesL p := not_obeys (f := filterTraces) (fun _ _ _ _ => filterTraces_iff) [] a w s0 d
/-- The two lists are changed. -/
theorem filterTraces_wrong1 : ¬FilterTracesL (fun a => altered (fun c => if target c = cs "_filter_trace" then { c with args := match c.args with | [f, i, e, t] => [f, e, i, t] | l => l } else c) (filterTraces a)) := filterTraces_wrong (k0, me1, two3) (gW [("inclusive", no)]) (by decide +kernel)
/-- The limit is left out. -/
theorem filterTraces_wrong2 : ¬FilterTracesL (fun a => reArg "Snapshot" (fun l => l.take 1) (filterTraces a)) := filterTraces_wrong (k0, me1, two3) (gW) (by decide +kernel)
theorem filterTraces_wrong3 : ¬FilterTracesL (fun a => do let _ ← filterTraces a; call "Snapshot" [.nil, .int 9]) := filterTraces_wrong (k0, me1, two3) (gW [] [("_filter_trace", [no])]) (by decide +kernel)
/-- No copy -/
theorem filterTraces_wrong4 : ¬FilterTracesL (fun a => reArg "Snapshot" (fun l => match l with | [_, m] => [.obj 21, m] | l => l) (filterTraces a)) := filterTraces_wrong (k0, me1, .nil) (gW [("_traces", o 21)]) (by decide +kernel)
/-- A list is not copied. -/
theorem filterTraces_wrong5 : ¬FilterTracesL (fun a => reArg "Snapshot" (fun l => match l with | [_, m] => [listV [t1], m] | l => l) (filterTraces a)) := filterTraces_wrong (k0, me1, .nil) (gW [("_traces", .ok (listV [t1]))]) (by decide +kernel)
theorem filterTraces_wrong6 : ¬FilterTracesL (fun a => passes "TypeError" (filterTraces a)) := filterTraces_wrong (k0, me1, .int 5) (gW [] [("isinstance", [no])]) (by decide +kernel)
theorem filterTraces_wrong7 : ¬FilterTracesL (fun a => retold (fun _ => cs "filters must be a list of filters") (filterTraces a)) := filterTraces_wrong (k0, me1, .int 5) (gW [] [("isinstance", [no])]) (by decide +kernel)

def GroupByL (p : Kinds × V × V × V → M V) : Prop := Obeys GroupByAt p
theorem groupBy_wrong {p : Kinds × V × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (groupBy a w s0)) : ¬GroupByL p := not_obeys (f := groupBy) (fun _ _ _ _ => groupBy_iff) [] a w s0 d
/-- By files for lines -/
theorem groupBy_wrong1 : ¬GroupByL (fun a => groupBy (a.1, a.2.1, st "filename", a.2.2.2)) := groupBy_wrong (gb (st "lineno")) (gW) (by decide +kernel)
theorem groupBy_wrong2 : ¬GroupByL (fun a => groupBy (a.1, a.2.1, st "lineno", a.2.2.2)) := groupBy_wrong (gb (st "filename")) (gW) (by decide +kernel)
theorem groupBy_wrong3 : ¬GroupByL (fun a => groupBy (a.1, a.2.1, st "lineno", a.2.2.2)) := groupBy_wrong (gb (st "traceback")) (gW) (by decide +kernel)
/-- cumulative is left out. -/
theorem groupBy_wrong4 : ¬GroupByL (fun a => groupBy (a.1, a.2.1, a.2.2.1, .bool false)) := groupBy_wrong (gb (st "lineno") (.bool true)) (gW) (by decide +kernel)
theorem groupBy_wrong5 : ¬GroupByL (fun a => passes "ValueError" (groupBy a)) := groupBy_wrong (gb (st "traceback") (.bool true)) (gW) (by decide +kernel)
theorem groupBy_wrong6 : ¬GroupByL (fun a => passes "ValueError" (groupBy a)) := groupBy_wrong (gb (st "x")) (gW) (by decide +kernel)
/-- The blocks are not counted. -/
theorem groupBy_wrong7 : ¬GroupByL (fun a => noSet "count" (groupBy a)) := groupBy_wrong (gb (st "lineno")) (gW) (by decide +kernel)
/-- The count begins with 0. -/
theorem groupBy_wrong8 : ¬GroupByL (fun a => altered (fun c => if c.fn = cs "Statistic" then { c with args := c.args.take 2 ++ [.int 0] } else c) (groupBy a)) := groupBy_wrong (gb (st "lineno")) (gW) (by decide +kernel)
/-- Another Traceback with the same hash is taken for equal. -/
theorem groupBy_wrong9 : ¬GroupByL (fun a => skip "==" (groupBy a)) := groupBy_wrong (gb (st "lineno")) (gW) (by decide +kernel)
/-- Equal Tracebacks are two entries. -/
theorem groupBy_wrong10 : ¬GroupByL (fun a => do let r ← groupBy a; return refill r (.dict (V.list [V.list [.obj 30, .obj 40], V.list [.obj 31, .obj 41]]))) := groupBy_wrong (gb (st "lineno")) (gW [] [("==", [yes])]) (by decide +kernel)
theorem groupBy_wrong11 : ¬GroupByL (fun a => passes "KeyError" (groupBy a)) := groupBy_wrong (gb (st "lineno")) (gW [] [("Traceback", [oops "KeyError" ["LookupError"]])]) (by decide +kernel)
/-- A KeyError of the addition leaves the old Statistic. -/
theorem groupBy_wrong12 : ¬GroupByL (fun a => do let r ← groupBy a; return refill r (.dict (V.list [V.list [.obj 30, .obj 40], V.list [.obj 31, .obj 41]]))) := groupBy_wrong (gb (st "lineno")) (gW [("size", oops "KeyError" ["LookupError"])]) (by decide +kernel)
/-- No new dict -/
theorem groupBy_wrong13 : ¬GroupByL (fun a => onAnswer inner (groupBy a)) := groupBy_wrong (gb (st "lineno")) (gW) (by decide +kernel)
/-- The truth of cumulative is asked once. -/
theorem groupBy_wrong14 : ¬GroupByL (fun a => do let b ← truthM a.2.2.2; groupBy (a.1, a.2.1, a.2.2.1, .bool b)) := groupBy_wrong (gb (st "lineno") (.obj 7)) (gW [] [("bool", [yes, no])]) (by decide +kernel)
/-- `'… %r' % (key_type,)`: the key of a subclass of tuple is written as a tuple. -/
theorem groupBy_wrong15 : ¬GroupByL (fun a => groupBy ({ a.1 with base := fun _ => none }, a.2)) := groupBy_wrong ({ k0 with base := fun _ => some (V.list [.int 1]) }, me1, .obj 7, .bool true) (gW [] [("==", [yes, no, no])]) (by decide +kernel)
theorem groupBy_wrong16 : ¬GroupByL (fun a => groupBy ({ a.1 with base := fun _ => some (V.list [.int 1]) }, a.2)) := groupBy_wrong ({ k0 with base := fun _ => some (V.list [.int 1, .int 2]) }, me1, .obj 7, .bool true) (gW [] [("==", [yes, no, no])]) (by decide +kernel)
/-- The frames are found by their types too: (1.0,) is another key than (1,). -/
theorem groupBy_wrong17 : ¬GroupByL (fun a => do let r ← groupBy a; let _ ← call "Traceback" [V.list [.int 0]]; return r) := groupBy_wrong (gb (st "traceback")) (gW [("_traces", .ok (V.list [V.list [.int 0, .int 1, V.list [.int 1], .int 1], V.list [.int 0, .int 1, V.list [fltV (F64.ofBits 4607182418800017408)], .int 1]]))]) (by decide +kernel)

def StatisticsL (p : V × V × Option V → M V) : Prop := Obeys StatisticsAt p
theorem statistics_wrong {p : V × V × Option V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (statistics a w s0)) : ¬StatisticsL p := not_obeys (f := statistics) (fun _ _ _ _ => statistics_iff) [] a w s0 d
/-- Another default -/
theorem statistics_wrong1 : ¬StatisticsL (fun a => statistics (a.1, a.2.1, some (dflt a.2.2 (.bool true)))) := statistics_wrong (me1, st "lineno", none) (gW) (by decide +kernel)
/-- The smallest first -/
theorem statistics_wrong2 : ¬StatisticsL (fun a => noKw "sort" (statistics a)) := statistics_wrong (me1, st "lineno", none) (gW) (by decide +kernel)
theorem statistics_wrong3 : ¬StatisticsL (fun a => skip "sort" (statistics a)) := statistics_wrong (me1, st "lineno", none) (gW) (by decide +kernel)
/-- What sort() gives -/
theorem statistics_wrong4 : ¬StatisticsL (fun a => onAnswer (fun _ => .none) (statistics a)) := statistics_wrong (me1, st "lineno", none) (gW) (by decide +kernel)
theorem statistics_wrong5 : ¬StatisticsL (fun a => passes "TypeError" (statistics a)) := statistics_wrong (me1, st "lineno", none) (gW [] [("sort", [oops "TypeError"])]) (by decide +kernel)

def CompareToL (p : V × V × V × Option V → M V) : Prop := Obeys CompareToAt p
theorem compareTo_wrong {p : V × V × V × Option V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (compareTo a w s0)) : ¬CompareToL p := not_obeys (f := compareTo) (fun _ _ _ _ => compareTo_iff) [] a w s0 d
/-- Another default -/
theorem compareTo_wrong1 : ¬CompareToL (fun a => compareTo (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2 (.bool true)))) := compareTo_wrong (me1, .obj 2, st "lineno", none) (gW) (by decide +kernel)
/-- Old and new are changed. -/
theorem compareTo_wrong2 : ¬CompareToL (fun a => reArg "_compare_grouped_stats" List.reverse (compareTo a)) := compareTo_wrong (me1, .obj 2, st "lineno", none) (gW) (by decide +kernel)
theorem compareTo_wrong3 : ¬CompareToL (fun a => compareTo (a.2.1, a.1, a.2.2)) := compareTo_wrong (me1, .obj 2, st "lineno", none) (gW) (by decide +kernel)
theorem compareTo_wrong4 : ¬CompareToL (fun a => noKw "sort" (compareTo a)) := compareTo_wrong (me1, .obj 2, st "lineno", none) (gW) (by decide +kernel)
theorem compareTo_wrong5 : ¬CompareToL (fun a => onAnswer (fun _ => .none) (compareTo a)) := compareTo_wrong (me1, .obj 2, st "lineno", none) (gW) (by decide +kernel)
theorem compareTo_wrong6 : ¬CompareToL (fun a => passes "ValueError" (compareTo a)) := compareTo_wrong (me1, .obj 2, st "lineno", none) (gW [] [("_group_by", [o 60, oops "ValueError"])]) (by decide +kernel)

def TakeSnapshotL (p : Unit → M V) : Prop := Obeys TakeSnapshotAt p
theorem takeSnapshot_wrong {p : Unit → M V} (a w) (d : look [] (p a w s0) ≠ look [] (takeSnapshot a w s0)) : ¬TakeSnapshotL p := not_obeys (f := takeSnapshot) (fun _ _ _ _ => takeSnapshot_iff) [] a w s0 d
/-- is_tracing() is not asked. -/
theorem takeSnapshot_wrong1 : ¬TakeSnapshotL (fun _ => do let t ← call "_get_traces"; let l ← call "get_traceback_limit"; call "Snapshot" [t, l]) := takeSnapshot_wrong () (gW [] [("is_tracing", [no])]) (by decide +kernel)
theorem takeSnapshot_wrong2 : ¬TakeSnapshotL (fun a => passes "RuntimeError" (takeSnapshot a)) := takeSnapshot_wrong () (gW [] [("is_tracing", [no])]) (by decide +kernel)
theorem takeSnapshot_wrong3 : ¬TakeSnapshotL (fun a => reArg "Snapshot" List.reverse (takeSnapshot a)) := takeSnapshot_wrong () (gW) (by decide +kernel)
theorem takeSnapshot_wrong4 : ¬TakeSnapshotL (fun a => reArg "Snapshot" (fun l => l.take 1) (takeSnapshot a)) := takeSnapshot_wrong () (gW) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm
