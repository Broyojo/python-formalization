import PyLean.TextLibs.Tm.Stats
import PyLean.TextLibs.Hs.Wrong

/-! Lib/tracemalloc.py: the laws of Tm/Stats.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)

/-- isinstance() and `==` say True, and _format_size() gives "1 B". -/
def aW (l : List (String × A) := []) (r : List (String × List A) := []) : World := slW l (r ++ [("isinstance", [yes]), ("==", [yes]), ("hash", [.ok (.int 5)]), ("_format_size", [.ok (st "1 B")]), ("str", [.ok (st "x")]), ("repr", [.ok (st "y")]), ("format", [.ok (st "z")])])
def nA : List (String × A) := [("traceback", o 4), ("size", .ok (.int 2048)), ("count", .ok (.int 3)), ("size_diff", .ok (.int (-7))), ("count_diff", .ok (.int 2)), ("_frame", .ok (V.list [st "f", .int 8])), ("filename", .ok (st "f")), ("lineno", .ok (.int 8))]
def two' : V × V := (me1, .obj 2)
/-- NotImplemented as another value -/
def niAs (v : V) (m : M V) : M V := onAnswer (fun r => if r = cls "NotImplemented" then v else r) m
/-- A text with more behind it -/
def _root_.PyLean.TextLibs.Pdb.Out.V.cat (v : V) (t : String) : V := match v with | .str u => .str (u ++ cs t) | v => v

def FormatSizeL (p : V × V → M V) : Prop := Obeys FormatSizeAt p
theorem formatSize_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (formatSize a w s0)) : ¬FormatSizeL p := not_obeys (f := formatSize) (fun _ _ _ _ => formatSize_iff) [] a w s0 d
theorem formatSize_wrong1 : ¬FormatSizeL (fun a => formatSize (a.1, .bool true)) := formatSize_wrong (.int 1536, .bool false) (aW) (by decide +kernel)
/-- 99 bytes with a digit behind the point -/
theorem formatSize_wrong2 : ¬FormatSizeL (fun a => match numV a.1 with | some z => do let t ← textN false (decide (below 100 z = true)) z; return .str (t ++ cs " B") | none => formatSize a) := formatSize_wrong (.int 99, .bool false) (aW) (by decide +kernel)
/-- A unit is 1000. -/
theorem formatSize_wrong3 : ¬FormatSizeL (fun a => match a.1 with | .int i => formatSize (.int (i / 1000 * 1024), a.2) | _ => formatSize a) := formatSize_wrong (.int 102400, .bool false) (aW) (by decide +kernel)
theorem formatSize_wrong4 : ¬FormatSizeL (fun a => passes "TypeError" (formatSize a)) := formatSize_wrong (.none, .bool false) (aW) (by decide +kernel)
/-- `sign is not None` -/
theorem formatSize_wrong5 : ¬FormatSizeL (fun a => formatSize (a.1, .bool (decide (a.2 ≠ .none)))) := formatSize_wrong (.int 1536, .int 0) (aW) (by decide +kernel)
/-- No TiB: None is given. -/
theorem formatSize_wrong6 : ¬FormatSizeL (fun a => match numV a.1 with | some z => sized a.2 ["B", "KiB", "MiB", "GiB"] z | none => formatSize a) := formatSize_wrong (.int 1200000000000000000, .bool false) (aW) (by decide +kernel)
/-- KiB from 1024 on -/
theorem formatSize_wrong7 : ¬FormatSizeL (fun a => match numV a.1 with | some z => if below 1024 z = true then formatSize a else lessM z fun z => sized a.2 ["KiB", "MiB", "GiB", "TiB"] z | none => formatSize a) := formatSize_wrong (.int 10239, .bool false) (aW) (by decide +kernel)
theorem formatSize_wrong8 : ¬FormatSizeL (fun a => passes "OverflowError" (formatSize a)) := formatSize_wrong (.int (10 ^ 330), .bool false) (aW) (by decide +kernel)
/-- `type(sign) is float or sign`: 0.0 is true. -/
theorem formatSize_wrong9 : ¬FormatSizeL (fun a => if (fltOf a.2).isSome = true then formatSize (a.1, .bool true) else formatSize a) := formatSize_wrong (.int 5, fltV (F64.zero false)) (aW) (by decide +kernel)
/-- A nan is false. -/
theorem formatSize_wrong10 : ¬FormatSizeL (fun a => match fltOf a.2 with | some x => formatSize (a.1, .bool (F64.lt (F64.zero false) x.abs)) | none => formatSize a) := formatSize_wrong (.int 5, fltV (F64.ofBits 9221120237041090560)) (aW) (by decide +kernel)
theorem formatSize_wrong11 : ¬FormatSizeL (fun a => if a.1 = .dict .nil then return .none else formatSize a) := formatSize_wrong (.dict .nil, .none) (aW) (by decide +kernel)

def StatInitL (p : V × V × V × V → M V) : Prop := Obeys StatInitAt p
theorem statInit_wrong {p : V × V × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (statInit a w s0)) : ¬StatInitL p := not_obeys (f := statInit) (fun _ _ _ _ => statInit_iff) [] a w s0 d
theorem statInit_wrong1 : ¬StatInitL (fun a => noSet "traceback" (statInit a)) := statInit_wrong (me1, .obj 4, .int 5, .int 6) (aW) (by decide +kernel)
theorem statInit_wrong2 : ¬StatInitL (fun a => noSet "size" (statInit a)) := statInit_wrong (me1, .obj 4, .int 5, .int 6) (aW) (by decide +kernel)
theorem statInit_wrong3 : ¬StatInitL (fun a => noSet "count" (statInit a)) := statInit_wrong (me1, .obj 4, .int 5, .int 6) (aW) (by decide +kernel)
/-- The object is given. -/
theorem statInit_wrong4 : ¬StatInitL (fun a => onAnswer (fun _ => a.1) (statInit a)) := statInit_wrong (me1, .obj 4, .int 5, .int 6) (aW) (by decide +kernel)
theorem statInit_wrong5 : ¬StatInitL (fun a => passes "AttributeError" (statInit a)) := statInit_wrong (me1, .obj 4, .int 5, .int 6) (aW [] [("setattr", [oops "AttributeError"])]) (by decide +kernel)
theorem statInit_wrong6 : ¬StatInitL (fun a => statInit (a.1, a.2.1, a.2.2.2, a.2.2.1)) := statInit_wrong (me1, .obj 4, .int 5, .int 6) (aW) (by decide +kernel)

def StatHashL (p : V → M V) : Prop := Obeys StatHashAt p
theorem statHash_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (statHash a w s0)) : ¬StatHashL p := not_obeys (f := statHash) (fun _ _ _ _ => hashOn_iff) [] a w s0 d
theorem statHash_wrong1 : ¬StatHashL (hashOn ["traceback", "size"]) := statHash_wrong me1 (aW nA) (by decide +kernel)
theorem statHash_wrong2 : ¬StatHashL (hashOn ["size", "traceback", "count"]) := statHash_wrong me1 (aW nA) (by decide +kernel)
/-- No hash() -/
theorem statHash_wrong3 : ¬StatHashL (fun o => do return V.list (← reads o ["traceback", "size", "count"])) := statHash_wrong me1 (aW nA) (by decide +kernel)
theorem statHash_wrong4 : ¬StatHashL (fun o => passes "TypeError" (hashOn ["traceback", "size", "count"] o)) := statHash_wrong me1 (aW nA [("hash", [oops "TypeError"])]) (by decide +kernel)

def StatEqL (p : V × V → M V) : Prop := Obeys StatEqAt p
theorem statEq_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (statEq a w s0)) : ¬StatEqL p := not_obeys (f := statEq) (fun _ _ _ _ => eqOn_iff) [] a w s0 d
/-- Another class is compared too. -/
theorem statEq_wrong1 : ¬StatEqL (fun a => sameBy a.1 a.2 ["traceback", "size", "count"]) := statEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- False in the place of NotImplemented -/
theorem statEq_wrong2 : ¬StatEqL (fun a => niAs (.bool false) (eqOn "Statistic" ["traceback", "size", "count"] a)) := statEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- The answer of the last == is made a bool. -/
theorem statEq_wrong3 : ¬StatEqL (fun a => do return .bool (← truthM (← eqOn "Statistic" ["traceback", "size", "count"] a))) := statEq_wrong two' (aW (("count", o 4) :: nA) [("==", [o 5])]) (by decide +kernel)
theorem statEq_wrong4 : ¬StatEqL (fun a => passes "ValueError" (eqOn "Statistic" ["traceback", "size", "count"] a)) := statEq_wrong two' (aW nA [("==", [oops "ValueError"])]) (by decide +kernel)
/-- The last attribute is not compared. -/
theorem statEq_wrong5 : ¬StatEqL (fun a => eqOn "Statistic" ["traceback", "size"] a) := statEq_wrong two' (aW nA) (by decide +kernel)
theorem statEq_wrong6 : ¬StatEqL (fun a => eqOn "Statistic" ["size", "traceback", "count"] a) := statEq_wrong two' (aW nA) (by decide +kernel)

def StatStrL (p : Kinds × V → M V) : Prop := Obeys StatStrAt p
theorem statStr_wrong {p : Kinds × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (statStr a w s0)) : ¬StatStrL p := not_obeys (f := statStr) (fun _ _ _ _ => statStr_iff) [] a w s0 d
/-- sign is left out. -/
theorem statStr_wrong1 : ¬StatStrL (fun a => reArg "_format_size" (fun l => l.take 1) (statStr a)) := statStr_wrong (k0, me1) (aW nA) (by decide +kernel)
theorem statStr_wrong2 : ¬StatStrL (fun a => attrAs "count" "size" (statStr a)) := statStr_wrong (k0, me1) (aW nA) (by decide +kernel)
/-- An average also for no blocks -/
theorem statStr_wrong3 : ¬StatStrL (fun a => do let r ← statStr a; return r.cat ", average=0 B") := statStr_wrong (k0, me1) (aW (("count", .ok (.int 0)) :: nA)) (by decide +kernel)
theorem statStr_wrong4 : ¬StatStrL (fun a => passes "TypeError" (statStr a)) := statStr_wrong (k0, me1) (aW (("count", .ok .none) :: nA)) (by decide +kernel)
theorem statStr_wrong5 : ¬StatStrL (fun a => passes "ValueError" (statStr a)) := statStr_wrong (k0, me1) (aW nA [("_format_size", [oops "ValueError"])]) (by decide +kernel)
/-- The limit of 4300 digits -/
theorem statStr_wrong6 : ¬StatStrL (fun a => passes "ValueError" (statStr a)) := statStr_wrong (k0, me1) (aW (("count", .ok (.int (10 ^ 4301))) :: nA)) (by decide +kernel)
/-- count is read once more. -/
theorem statStr_wrong7 : ¬StatStrL (fun a => do let r ← statStr a; let c ← readP a.2 "count"; let _ ← truthM c; return r) := statStr_wrong (k0, me1) (aW nA) (by decide +kernel)

def StatReprL (p : Kinds × V → M V) : Prop := Obeys StatReprAt p
theorem statRepr_wrong {p : Kinds × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (statRepr a w s0)) : ¬StatReprL p := not_obeys (f := statRepr) (fun _ _ _ _ => statRepr_iff) [] a w s0 d
theorem statRepr_wrong1 : ¬StatReprL (fun a => attrAs "count" "size" (statRepr a)) := statRepr_wrong (k0, me1) (aW nA) (by decide +kernel)
theorem statRepr_wrong2 : ¬StatReprL (fun a => passes "TypeError" (statRepr a)) := statRepr_wrong (k0, me1) (aW (("size", .ok (st "x")) :: nA)) (by decide +kernel)
theorem statRepr_wrong3 : ¬StatReprL (fun a => do let r ← statRepr a; return r.cat " ") := statRepr_wrong (k0, me1) (aW nA) (by decide +kernel)
/-- str() in the place of repr() -/
theorem statRepr_wrong4 : ¬StatReprL (fun a => do let t ← strM (← readP a.2 "traceback"); let z ← pctI a.1 false 2 (← readP a.2 "size"); let c ← pctI a.1 false 3 (← readP a.2 "count"); return .str (cs "<Statistic traceback=" ++ (t ++ (cs " size=" ++ (z ++ (cs " count=" ++ (c ++ cs ">"))))))) := statRepr_wrong (k0, me1) (aW (("traceback", .ok (st "t")) :: nA)) (by decide +kernel)

def StatKeyL (p : V → M V) : Prop := Obeys StatKeyAt p
theorem statKey_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (statKey a w s0)) : ¬StatKeyL p := not_obeys (f := statKey) (fun _ _ _ _ => statKey_iff) [] a w s0 d
theorem statKey_wrong1 : ¬StatKeyL (fun o => do return V.list (← reads o ["count", "size", "traceback"])) := statKey_wrong me1 (aW nA) (by decide +kernel)
theorem statKey_wrong2 : ¬StatKeyL (fun o => do return V.list (← reads o ["size", "count"])) := statKey_wrong me1 (aW nA) (by decide +kernel)
theorem statKey_wrong3 : ¬StatKeyL (fun o => do return V.list (← reads o ["size", "traceback", "count"])) := statKey_wrong me1 (aW nA) (by decide +kernel)
theorem statKey_wrong4 : ¬StatKeyL (fun o => passes "AttributeError" (statKey o)) := statKey_wrong me1 (aW (("count", oops "AttributeError") :: nA)) (by decide +kernel)

def DiffInitL (p : V × DiffArgs → M V) : Prop := Obeys DiffInitAt p
theorem diffInit_wrong {p : V × DiffArgs → M V} (a w) (d : look [] (p a w s0) ≠ look [] (diffInit a w s0)) : ¬DiffInitL p := not_obeys (f := diffInit) (fun _ _ _ _ => diffInit_iff) [] a w s0 d
theorem diffInit_wrong1 : ¬DiffInitL (fun a => noSet "traceback" (diffInit a)) := diffInit_wrong (me1, ⟨.obj 4, .int 5, .int 6, .int 7, .int 8⟩) (aW) (by decide +kernel)
theorem diffInit_wrong2 : ¬DiffInitL (fun a => noSet "size" (diffInit a)) := diffInit_wrong (me1, ⟨.obj 4, .int 5, .int 6, .int 7, .int 8⟩) (aW) (by decide +kernel)
theorem diffInit_wrong3 : ¬DiffInitL (fun a => noSet "size_diff" (diffInit a)) := diffInit_wrong (me1, ⟨.obj 4, .int 5, .int 6, .int 7, .int 8⟩) (aW) (by decide +kernel)
theorem diffInit_wrong4 : ¬DiffInitL (fun a => noSet "count" (diffInit a)) := diffInit_wrong (me1, ⟨.obj 4, .int 5, .int 6, .int 7, .int 8⟩) (aW) (by decide +kernel)
theorem diffInit_wrong5 : ¬DiffInitL (fun a => noSet "count_diff" (diffInit a)) := diffInit_wrong (me1, ⟨.obj 4, .int 5, .int 6, .int 7, .int 8⟩) (aW) (by decide +kernel)
/-- The object is given. -/
theorem diffInit_wrong6 : ¬DiffInitL (fun a => onAnswer (fun _ => a.1) (diffInit a)) := diffInit_wrong (me1, ⟨.obj 4, .int 5, .int 6, .int 7, .int 8⟩) (aW) (by decide +kernel)
theorem diffInit_wrong7 : ¬DiffInitL (fun a => passes "AttributeError" (diffInit a)) := diffInit_wrong (me1, ⟨.obj 4, .int 5, .int 6, .int 7, .int 8⟩) (aW [] [("setattr", [oops "AttributeError"])]) (by decide +kernel)
theorem diffInit_wrong8 : ¬DiffInitL (fun a => diffInit (a.1, { a.2 with size := a.2.sizeDiff, sizeDiff := a.2.size })) := diffInit_wrong (me1, ⟨.obj 4, .int 5, .int 6, .int 7, .int 8⟩) (aW) (by decide +kernel)

def DiffHashL (p : V → M V) : Prop := Obeys DiffHashAt p
theorem diffHash_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (diffHash a w s0)) : ¬DiffHashL p := not_obeys (f := diffHash) (fun _ _ _ _ => hashOn_iff) [] a w s0 d
theorem diffHash_wrong1 : ¬DiffHashL (hashOn ["traceback", "size", "size_diff", "count"]) := diffHash_wrong me1 (aW nA) (by decide +kernel)
theorem diffHash_wrong2 : ¬DiffHashL (hashOn ["size", "traceback", "size_diff", "count", "count_diff"]) := diffHash_wrong me1 (aW nA) (by decide +kernel)
/-- No hash() -/
theorem diffHash_wrong3 : ¬DiffHashL (fun o => do return V.list (← reads o ["traceback", "size", "size_diff", "count", "count_diff"])) := diffHash_wrong me1 (aW nA) (by decide +kernel)
theorem diffHash_wrong4 : ¬DiffHashL (fun o => passes "TypeError" (hashOn ["traceback", "size", "size_diff", "count", "count_diff"] o)) := diffHash_wrong me1 (aW nA [("hash", [oops "TypeError"])]) (by decide +kernel)

def DiffEqL (p : V × V → M V) : Prop := Obeys DiffEqAt p
theorem diffEq_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (diffEq a w s0)) : ¬DiffEqL p := not_obeys (f := diffEq) (fun _ _ _ _ => eqOn_iff) [] a w s0 d
/-- Another class is compared too. -/
theorem diffEq_wrong1 : ¬DiffEqL (fun a => sameBy a.1 a.2 ["traceback", "size", "size_diff", "count", "count_diff"]) := diffEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- False in the place of NotImplemented -/
theorem diffEq_wrong2 : ¬DiffEqL (fun a => niAs (.bool false) (eqOn "StatisticDiff" ["traceback", "size", "size_diff", "count", "count_diff"] a)) := diffEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- The answer of the last == is made a bool. -/
theorem diffEq_wrong3 : ¬DiffEqL (fun a => do return .bool (← truthM (← eqOn "StatisticDiff" ["traceback", "size", "size_diff", "count", "count_diff"] a))) := diffEq_wrong two' (aW (("count_diff", o 4) :: nA) [("==", [o 5])]) (by decide +kernel)
theorem diffEq_wrong4 : ¬DiffEqL (fun a => passes "ValueError" (eqOn "StatisticDiff" ["traceback", "size", "size_diff", "count", "count_diff"] a)) := diffEq_wrong two' (aW nA [("==", [oops "ValueError"])]) (by decide +kernel)
/-- The last attribute is not compared. -/
theorem diffEq_wrong5 : ¬DiffEqL (fun a => eqOn "StatisticDiff" ["traceback", "size", "size_diff", "count"] a) := diffEq_wrong two' (aW nA) (by decide +kernel)
theorem diffEq_wrong6 : ¬DiffEqL (fun a => eqOn "StatisticDiff" ["size", "traceback", "size_diff", "count", "count_diff"] a) := diffEq_wrong two' (aW nA) (by decide +kernel)

def DiffStrL (p : Kinds × V → M V) : Prop := Obeys DiffStrAt p
theorem diffStr_wrong {p : Kinds × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (diffStr a w s0)) : ¬DiffStrL p := not_obeys (f := diffStr) (fun _ _ _ _ => diffStr_iff) [] a w s0 d
/-- sign is left out. -/
theorem diffStr_wrong1 : ¬DiffStrL (fun a => reArg "_format_size" (fun l => l.take 1) (diffStr a)) := diffStr_wrong (k0, me1) (aW nA) (by decide +kernel)
theorem diffStr_wrong2 : ¬DiffStrL (fun a => attrAs "count" "size" (diffStr a)) := diffStr_wrong (k0, me1) (aW nA) (by decide +kernel)
/-- An average also for no blocks -/
theorem diffStr_wrong3 : ¬DiffStrL (fun a => do let r ← diffStr a; return r.cat ", average=0 B") := diffStr_wrong (k0, me1) (aW (("count", .ok (.int 0)) :: nA)) (by decide +kernel)
theorem diffStr_wrong4 : ¬DiffStrL (fun a => passes "TypeError" (diffStr a)) := diffStr_wrong (k0, me1) (aW (("count", .ok .none) :: nA)) (by decide +kernel)
theorem diffStr_wrong5 : ¬DiffStrL (fun a => passes "ValueError" (diffStr a)) := diffStr_wrong (k0, me1) (aW nA [("_format_size", [oops "ValueError"])]) (by decide +kernel)
/-- The limit of 4300 digits -/
theorem diffStr_wrong6 : ¬DiffStrL (fun a => passes "ValueError" (diffStr a)) := diffStr_wrong (k0, me1) (aW (("count", .ok (.int (10 ^ 4301))) :: nA)) (by decide +kernel)
/-- count is read once more. -/
theorem diffStr_wrong7 : ¬DiffStrL (fun a => do let r ← diffStr a; let c ← readP a.2 "count"; let _ ← truthM c; return r) := diffStr_wrong (k0, me1) (aW nA) (by decide +kernel)
/-- The difference without its sign -/
theorem diffStr_wrong8 : ¬DiffStrL (fun a => reArg "_format_size" (fun l => match l with | [z, _] => [z, .bool false] | l => l) (diffStr a)) := diffStr_wrong (k0, me1) (aW nA) (by decide +kernel)
/-- %i for %+i -/
theorem diffStr_wrong9 : ¬DiffStrL (fun a => onAnswer (fun r => match r with | .str t => .str (t.filter (· ≠ 43)) | r => r) (diffStr a)) := diffStr_wrong (k0, me1) (aW nA) (by decide +kernel)

def DiffReprL (p : Kinds × V → M V) : Prop := Obeys DiffReprAt p
theorem diffRepr_wrong {p : Kinds × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (diffRepr a w s0)) : ¬DiffReprL p := not_obeys (f := diffRepr) (fun _ _ _ _ => diffRepr_iff) [] a w s0 d
/-- %i for %+i -/
theorem diffRepr_wrong1 : ¬DiffReprL (fun a => onAnswer (fun r => match r with | .str t => .str (t.filter (· ≠ 43)) | r => r) (diffRepr a)) := diffRepr_wrong (k0, me1) (aW nA) (by decide +kernel)
theorem diffRepr_wrong2 : ¬DiffReprL (fun a => attrAs "count_diff" "count" (diffRepr a)) := diffRepr_wrong (k0, me1) (aW nA) (by decide +kernel)
theorem diffRepr_wrong3 : ¬DiffReprL (fun a => passes "TypeError" (diffRepr a)) := diffRepr_wrong (k0, me1) (aW (("size_diff", .ok (st "x")) :: nA)) (by decide +kernel)
theorem diffRepr_wrong4 : ¬DiffReprL (fun a => onAnswer (fun r => if r = r then st "" else r) (diffRepr a)) := diffRepr_wrong (k0, me1) (aW (("size_diff", .ok (.int 0)) :: nA)) (by decide +kernel)

def DiffKeyL (p : V → M V) : Prop := Obeys DiffKeyAt p
theorem diffKey_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (diffKey a w s0)) : ¬DiffKeyL p := not_obeys (f := diffKey) (fun _ _ _ _ => diffKey_iff) [] a w s0 d
/-- No abs() -/
theorem diffKey_wrong1 : ¬DiffKeyL (fun o => do return V.list (← reads o ["size_diff", "size", "count_diff", "count", "traceback"])) := diffKey_wrong me1 (aW nA) (by decide +kernel)
theorem diffKey_wrong2 : ¬DiffKeyL (fun o => attrAs "size" "count" (diffKey o)) := diffKey_wrong me1 (aW nA) (by decide +kernel)
theorem diffKey_wrong3 : ¬DiffKeyL (fun o => passes "TypeError" (diffKey o)) := diffKey_wrong me1 (aW (("size_diff", .ok .none) :: nA)) (by decide +kernel)
theorem diffKey_wrong4 : ¬DiffKeyL (fun o => onAnswer (fun r => match r with | .cons a l => .cons a (match l with | .cons _ l => l | l => l) | r => r) (diffKey o)) := diffKey_wrong me1 (aW nA) (by decide +kernel)

def CompareStatsL (p : V × V → M V) : Prop := Obeys CompareStatsAt p
theorem compareStats_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (compareStats a w s0)) : ¬CompareStatsL p := not_obeys (f := compareStats) (fun _ _ _ _ => compareStats_iff) [] a w s0 d
theorem compareStats_wrong1 : ¬CompareStatsL (fun a => compareStats (a.2, a.1)) := compareStats_wrong two' ((aW nA [("items", [.ok (V.list [V.list [st "t", .obj 7]])]), ("pop", [o 8])])) (by decide +kernel)
/-- pop() without a default -/
theorem compareStats_wrong2 : ¬CompareStatsL (fun a => reArg "()" (fun l => match l with | [f, t, .none] => [f, t] | l => l) (compareStats a)) := compareStats_wrong two' ((aW nA [("items", [.ok (V.list [V.list [st "t", .obj 7]])]), ("pop", [o 8])])) (by decide +kernel)
/-- The groups that are gone are left out. -/
theorem compareStats_wrong3 : ¬CompareStatsL (fun a => do let r ← newM 0 .nil; let l ← eachM (newOne a.1) (← iterM (← meth a.2 "items")); return refill r (V.list l)) := compareStats_wrong two' ((aW nA [("items", [.ok (V.list [V.list [st "t", .obj 7]])])])) (by decide +kernel)
theorem compareStats_wrong4 : ¬CompareStatsL (fun a => reArg "StatisticDiff" (fun l => match l with | [t, .int 0, d, c, e] => [t, d, d, c, e] | l => l) (compareStats a)) := compareStats_wrong two' ((aW nA [("items", [.ok (V.list [V.list [st "t", .obj 7]])]), ("pop", [o 8])])) (by decide +kernel)
theorem compareStats_wrong5 : ¬CompareStatsL (fun a => passes "ValueError" (compareStats a)) := compareStats_wrong two' (aW nA [("items", [.ok (V.list [V.list [st "t"]])])]) (by decide +kernel)
/-- No new list -/
theorem compareStats_wrong6 : ¬CompareStatsL (fun a => onAnswer inner (compareStats a)) := compareStats_wrong two' ((aW nA [("items", [.ok (V.list [V.list [st "t", .obj 7]])])])) (by decide +kernel)

def FrameInitL (p : V × V → M V) : Prop := Obeys FrameInitAt p
theorem frameInit_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (frameInit a w s0)) : ¬FrameInitL p := not_obeys (f := frameInit) (fun _ _ _ _ => frameInit_iff) [] a w s0 d
theorem frameInit_wrong1 : ¬FrameInitL (fun a => noSet "_frame" (frameInit a)) := frameInit_wrong (me1, V.list [st "f", .int 8]) (aW) (by decide +kernel)
/-- The object is given. -/
theorem frameInit_wrong2 : ¬FrameInitL (fun a => onAnswer (fun _ => a.1) (frameInit a)) := frameInit_wrong (me1, V.list [st "f", .int 8]) (aW) (by decide +kernel)
theorem frameInit_wrong3 : ¬FrameInitL (fun a => passes "AttributeError" (frameInit a)) := frameInit_wrong (me1, V.list [st "f", .int 8]) (aW [] [("setattr", [oops "AttributeError"])]) (by decide +kernel)
theorem frameInit_wrong4 : ¬FrameInitL (fun a => if a.2 = .none then return .none else frameInit a) := frameInit_wrong (me1, .none) (aW) (by decide +kernel)

def FrameFileL (p : V → M V) : Prop := Obeys FrameFileAt p
theorem frameFile_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (frameFile a w s0)) : ¬FrameFileL p := not_obeys (f := frameFile) (fun _ _ _ _ => fieldAt_iff) [] a w s0 d
theorem frameFile_wrong1 : ¬FrameFileL (fieldAt "_frame" 1) := frameFile_wrong me1 (aW [("_frame", .ok (V.list [st "f", .int 8])), ("_trace", .ok (V.list [.int 0, .int 9]))]) (by decide +kernel)
theorem frameFile_wrong2 : ¬FrameFileL (fun o => passes "IndexError" (fieldAt "_frame" 0 o)) := frameFile_wrong me1 (aW [("_frame", .ok .nil)]) (by decide +kernel)
/-- A tuple is asked. -/
theorem frameFile_wrong3 : ¬FrameFileL (fun o => do let v ← readP o "_frame"; call "[]" [v, .int 0]) := frameFile_wrong me1 (aW [("_frame", .ok (V.list [st "f", .int 8]))]) (by decide +kernel)
theorem frameFile_wrong4 : ¬FrameFileL (fun o => passes "TypeError" (fieldAt "_frame" 0 o)) := frameFile_wrong me1 (aW [("_frame", .ok .none)]) (by decide +kernel)

def FrameLineL (p : V → M V) : Prop := Obeys FrameLineAt p
theorem frameLine_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (frameLine a w s0)) : ¬FrameLineL p := not_obeys (f := frameLine) (fun _ _ _ _ => fieldAt_iff) [] a w s0 d
theorem frameLine_wrong1 : ¬FrameLineL (fieldAt "_frame" 0) := frameLine_wrong me1 (aW [("_frame", .ok (V.list [st "f", .int 8])), ("_trace", .ok (V.list [.int 0, .int 9]))]) (by decide +kernel)
theorem frameLine_wrong2 : ¬FrameLineL (fun o => passes "IndexError" (fieldAt "_frame" 1 o)) := frameLine_wrong me1 (aW [("_frame", .ok .nil)]) (by decide +kernel)
/-- A tuple is asked. -/
theorem frameLine_wrong3 : ¬FrameLineL (fun o => do let v ← readP o "_frame"; call "[]" [v, .int 1]) := frameLine_wrong me1 (aW [("_frame", .ok (V.list [st "f", .int 8]))]) (by decide +kernel)
theorem frameLine_wrong4 : ¬FrameLineL (fun o => passes "TypeError" (fieldAt "_frame" 1 o)) := frameLine_wrong me1 (aW [("_frame", .ok .none)]) (by decide +kernel)

def FrameEqL (p : V × V → M V) : Prop := Obeys FrameEqAt p
theorem frameEq_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (frameEq a w s0)) : ¬FrameEqL p := not_obeys (f := frameEq) (fun _ _ _ _ => eqOn_iff) [] a w s0 d
/-- Another class is compared too. -/
theorem frameEq_wrong1 : ¬FrameEqL (fun a => sameBy a.1 a.2 ["_frame"]) := frameEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- False in the place of NotImplemented -/
theorem frameEq_wrong2 : ¬FrameEqL (fun a => niAs (.bool false) (eqOn "Frame" ["_frame"] a)) := frameEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- The answer of the last == is made a bool. -/
theorem frameEq_wrong3 : ¬FrameEqL (fun a => do return .bool (← truthM (← eqOn "Frame" ["_frame"] a))) := frameEq_wrong two' (aW (("_frame", o 4) :: nA) [("==", [o 5])]) (by decide +kernel)
theorem frameEq_wrong4 : ¬FrameEqL (fun a => passes "ValueError" (eqOn "Frame" ["_frame"] a)) := frameEq_wrong two' (aW nA [("==", [oops "ValueError"])]) (by decide +kernel)
/-- The sides are changed. -/
theorem frameEq_wrong5 : ¬FrameEqL (fun a => ofClass "Frame" a.2 (sameBy a.2 a.1 ["_frame"])) := frameEq_wrong two' (aW nA) (by decide +kernel)

def FrameLtL (p : V × V → M V) : Prop := Obeys FrameLtAt p
theorem frameLt_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (frameLt a w s0)) : ¬FrameLtL p := not_obeys (f := frameLt) (fun _ _ _ _ => ltOn_iff) [] a w s0 d
theorem frameLt_wrong1 : ¬FrameLtL (fun a => do ltM (← readP a.1 "_frame") (← readP a.2 "_frame")) := frameLt_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
theorem frameLt_wrong2 : ¬FrameLtL (fun a => niAs (.bool false) (ltOn "Frame" "_frame" a)) := frameLt_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- The other is less. -/
theorem frameLt_wrong3 : ¬FrameLtL (fun a => ofClass "Frame" a.2 do ltM (← readP a.2 "_frame") (← readP a.1 "_frame")) := frameLt_wrong two' (aW) (by decide +kernel)
theorem frameLt_wrong4 : ¬FrameLtL (fun a => passes "TypeError" (ltOn "Frame" "_frame" a)) := frameLt_wrong two' (aW nA [("<", [oops "TypeError"])]) (by decide +kernel)

def FrameHashL (p : V → M V) : Prop := Obeys FrameHashAt p
theorem frameHash_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (frameHash a w s0)) : ¬FrameHashL p := not_obeys (f := frameHash) (fun _ _ _ _ => hashAt_iff) [] a w s0 d
theorem frameHash_wrong1 : ¬FrameHashL (fun o => readP o "_frame") := frameHash_wrong me1 (aW nA) (by decide +kernel)
/-- The hash of a tuple of it -/
theorem frameHash_wrong2 : ¬FrameHashL (fun o => do call "hash" [V.list [← readP o "_frame"]]) := frameHash_wrong me1 (aW nA) (by decide +kernel)
theorem frameHash_wrong3 : ¬FrameHashL (fun o => do call "hash" [o]) := frameHash_wrong me1 (aW nA) (by decide +kernel)
theorem frameHash_wrong4 : ¬FrameHashL (fun o => passes "TypeError" (hashAt "_frame" o)) := frameHash_wrong me1 (aW nA [("hash", [oops "TypeError"])]) (by decide +kernel)

def FrameStrL (p : V → M V) : Prop := Obeys FrameStrAt p
theorem frameStr_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (frameStr a w s0)) : ¬FrameStrL p := not_obeys (f := frameStr) (fun _ _ _ _ => frameStr_iff) [] a w s0 d
theorem frameStr_wrong1 : ¬FrameStrL (fun o => do let l ← strM (← readP o "lineno"); let f ← strM (← readP o "filename"); return .str (f ++ (cs ":" ++ l))) := frameStr_wrong me1 (aW nA) (by decide +kernel)
theorem frameStr_wrong2 : ¬FrameStrL (fun o => attrAs "lineno" "filename" (frameStr o)) := frameStr_wrong me1 (aW nA) (by decide +kernel)
theorem frameStr_wrong3 : ¬FrameStrL (fun o => passes "IndexError" (frameStr o)) := frameStr_wrong me1 (aW [("lineno", oops "IndexError")]) (by decide +kernel)
/-- str() after both were read -/
theorem frameStr_wrong4 : ¬FrameStrL (fun o => do let f ← readP o "filename"; let l ← readP o "lineno"; let f ← strM f; let l ← strM l; return .str (f ++ (cs ":" ++ l))) := frameStr_wrong me1 (aW [("filename", o 4), ("lineno", o 5)] [("str", [.ok (st "x")])]) (by decide +kernel)

def FrameReprL (p : V → M V) : Prop := Obeys FrameReprAt p
theorem frameRepr_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (frameRepr a w s0)) : ¬FrameReprL p := not_obeys (f := frameRepr) (fun _ _ _ _ => frameRepr_iff) [] a w s0 d
/-- %s for %r -/
theorem frameRepr_wrong1 : ¬FrameReprL (fun o => do let f ← strM (← readP o "filename"); let l ← reprM (← readP o "lineno"); return .str (cs "<Frame filename=" ++ (f ++ (cs " lineno=" ++ (l ++ cs ">"))))) := frameRepr_wrong me1 (aW nA) (by decide +kernel)
theorem frameRepr_wrong2 : ¬FrameReprL (fun o => attrAs "lineno" "filename" (frameRepr o)) := frameRepr_wrong me1 (aW nA) (by decide +kernel)
theorem frameRepr_wrong3 : ¬FrameReprL (fun o => passes "IndexError" (frameRepr o)) := frameRepr_wrong me1 (aW [("lineno", oops "IndexError")]) (by decide +kernel)
theorem frameRepr_wrong4 : ¬FrameReprL (fun o => do let r ← frameRepr o; return r.cat ">") := frameRepr_wrong me1 (aW nA) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm
