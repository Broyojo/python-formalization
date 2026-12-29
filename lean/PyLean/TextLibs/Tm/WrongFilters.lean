import PyLean.TextLibs.Tm.Filters
import PyLean.TextLibs.Tm.WrongTrace

/-! Lib/tracemalloc.py: the laws of Tm/Filters.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)

def fA : List (String × A) := [("inclusive", yes), ("_filename_pattern", .ok (st "p")), ("lineno", .ok (.int 7)), ("all_frames", yes), ("domain", .ok (.int 1)), ("_domain", .ok (.int 2))]
def fW (l : List (String × A) := []) (r : List (String × List A) := []) : World := aW (l ++ fA) (r ++ [("os.path.normcase", [.ok (st "a.pyc")]), ("_normalize_filename", [.ok (st "n")]), ("fnmatch.fnmatch", [yes]), ("_match_frame_impl", [no]), ("_match_frame", [o 6]), ("_match_traceback", [yes])])

def NormNameL (p : V → M V) : Prop := Obeys NormNameAt p
theorem normName_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (normName a w s0)) : ¬NormNameL p := not_obeys (f := normName) (fun _ _ _ _ => normName_iff) [] a w s0 d
/-- The c is kept. -/
theorem normName_wrong1 : ¬NormNameL (fun f => do call "os.path.normcase" [f]) := normName_wrong (st "A.pyc") (fW) (by decide +kernel)
/-- Two characters are cut. -/
theorem normName_wrong2 : ¬NormNameL (fun f => do let r ← normName f; getM r (sliceW .none (.int (-1)) .none)) := normName_wrong (st "A.pyc") (fW) (by decide +kernel)
/-- A .pyo too -/
theorem normName_wrong3 : ¬NormNameL (fun f => do let r ← normName f; if r = st "a.pyo" then return st "a.py" else return r) := normName_wrong (st "a.pyo") (fW [] [("os.path.normcase", [.ok (st "a.pyo")])]) (by decide +kernel)
theorem normName_wrong4 : ¬NormNameL (fun f => do let r ← call "os.path.normcase" [f]; if r = st "a.pyc" then return f else return r) := normName_wrong (st "A.pyc") (fW) (by decide +kernel)
theorem normName_wrong5 : ¬NormNameL (fun f => passes "TypeError" (normName f)) := normName_wrong (.none) (fW [] [("os.path.normcase", [oops "TypeError"])]) (by decide +kernel)

def BaseInitL (p : V × V → M V) : Prop := Obeys BaseInitAt p
theorem baseInit_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (baseInit a w s0)) : ¬BaseInitL p := not_obeys (f := baseInit) (fun _ _ _ _ => baseInit_iff) [] a w s0 d
theorem baseInit_wrong1 : ¬BaseInitL (fun a => noSet "inclusive" (baseInit a)) := baseInit_wrong (me1, .int 5) (aW) (by decide +kernel)
/-- The object is given. -/
theorem baseInit_wrong2 : ¬BaseInitL (fun a => onAnswer (fun _ => a.1) (baseInit a)) := baseInit_wrong (me1, .int 5) (aW) (by decide +kernel)
theorem baseInit_wrong3 : ¬BaseInitL (fun a => passes "AttributeError" (baseInit a)) := baseInit_wrong (me1, .int 5) (aW [] [("setattr", [oops "AttributeError"])]) (by decide +kernel)
/-- A bool is made of it. -/
theorem baseInit_wrong4 : ¬BaseInitL (fun a => do baseInit (a.1, .bool (← truthM a.2))) := baseInit_wrong (me1, .int 5) (aW) (by decide +kernel)

def BaseMatchL (p : V × V → M V) : Prop := Obeys BaseMatchAt p
theorem baseMatch_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (baseMatch a w s0)) : ¬BaseMatchL p := not_obeys (f := baseMatch) (fun _ _ _ _ => baseMatch_iff) [] a w s0 d
theorem baseMatch_wrong1 : ¬BaseMatchL (fun _ => return .none) := baseMatch_wrong (me1, .none) (aW) (by decide +kernel)
theorem baseMatch_wrong2 : ¬BaseMatchL (fun _ => return cls "NotImplemented") := baseMatch_wrong (me1, .none) (aW) (by decide +kernel)
/-- Another exception -/
theorem baseMatch_wrong3 : ¬BaseMatchL (fun _ => raise (typeX [])) := baseMatch_wrong (me1, .none) (aW) (by decide +kernel)

def FilterInitL (p : V × FilterArgs → M V) : Prop := Obeys FilterInitAt p
theorem filterInit_wrong {p : V × FilterArgs → M V} (a w) (d : look [] (p a w s0) ≠ look [] (filterInit a w s0)) : ¬FilterInitL p := not_obeys (f := filterInit) (fun _ _ _ _ => filterInit_iff) [] a w s0 d
theorem filterInit_wrong1 : ¬FilterInitL (fun a => noSet "inclusive" (filterInit a)) := filterInit_wrong (me1, { inclusive := .bool true, pattern := st "p" }) (fW) (by decide +kernel)
theorem filterInit_wrong2 : ¬FilterInitL (fun a => noSet "_filename_pattern" (filterInit a)) := filterInit_wrong (me1, { inclusive := .bool true, pattern := st "p" }) (fW) (by decide +kernel)
theorem filterInit_wrong3 : ¬FilterInitL (fun a => noSet "lineno" (filterInit a)) := filterInit_wrong (me1, { inclusive := .bool true, pattern := st "p" }) (fW) (by decide +kernel)
theorem filterInit_wrong4 : ¬FilterInitL (fun a => noSet "all_frames" (filterInit a)) := filterInit_wrong (me1, { inclusive := .bool true, pattern := st "p" }) (fW) (by decide +kernel)
theorem filterInit_wrong5 : ¬FilterInitL (fun a => noSet "domain" (filterInit a)) := filterInit_wrong (me1, { inclusive := .bool true, pattern := st "p" }) (fW) (by decide +kernel)
/-- Another default -/
theorem filterInit_wrong6 : ¬FilterInitL (fun a => filterInit (a.1, { a.2 with frames := some (dflt a.2.frames (.bool true)) })) := filterInit_wrong (me1, { inclusive := .bool true, pattern := st "p" }) (fW) (by decide +kernel)
theorem filterInit_wrong7 : ¬FilterInitL (fun a => filterInit (a.1, { a.2 with lineno := none })) := filterInit_wrong (me1, { inclusive := .bool true, pattern := st "p", lineno := some (.int 3) }) (fW) (by decide +kernel)
theorem filterInit_wrong8 : ¬FilterInitL (fun a => skip "super().__init__" (filterInit a)) := filterInit_wrong (me1, { inclusive := .bool true, pattern := st "p" }) (fW) (by decide +kernel)
theorem filterInit_wrong9 : ¬FilterInitL (fun a => skip "_normalize_filename" (filterInit a)) := filterInit_wrong (me1, { inclusive := .bool true, pattern := st "p" }) (fW) (by decide +kernel)
theorem filterInit_wrong10 : ¬FilterInitL (fun a => filterInit (a.1, { a.2 with domain := some (dflt a.2.domain (.int 0)) })) := filterInit_wrong (me1, { inclusive := .bool true, pattern := st "p" }) (fW) (by decide +kernel)

def FilterPatternL (p : V → M V) : Prop := Obeys FilterPatternAt p
theorem filterPattern_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (filterPattern a w s0)) : ¬FilterPatternL p := not_obeys (f := filterPattern) (fun _ _ _ _ => give_iff) [] a w s0 d
theorem filterPattern_wrong1 : ¬FilterPatternL (fun o => do call "_normalize_filename" [← readP o "_filename_pattern"]) := filterPattern_wrong me1 (fW) (by decide +kernel)
theorem filterPattern_wrong2 : ¬FilterPatternL (fun o => readP o "filename_pattern") := filterPattern_wrong me1 (fW) (by decide +kernel)
theorem filterPattern_wrong3 : ¬FilterPatternL (fun o => passes "AttributeError" (filterPattern o)) := filterPattern_wrong me1 (fW [("_filename_pattern", oops "AttributeError")]) (by decide +kernel)

def MatchImplL (p : V × V × V → M V) : Prop := Obeys MatchImplAt p
theorem matchImpl_wrong {p : V × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (matchImpl a w s0)) : ¬MatchImplL p := not_obeys (f := matchImpl) (fun _ _ _ _ => matchImpl_iff) [] a w s0 d
theorem matchImpl_wrong1 : ¬MatchImplL (fun a => do let _ ← matchImpl a; return .bool false) := matchImpl_wrong (me1, st "f", .int 7) (fW [("lineno", .ok .none)]) (by decide +kernel)
theorem matchImpl_wrong2 : ¬MatchImplL (fun a => attrAs "lineno" "x" (matchImpl a)) := matchImpl_wrong (me1, st "f", .int 7) (fW [("lineno", .ok (.int 8))]) (by decide +kernel)
/-- The line is left out. -/
theorem matchImpl_wrong3 : ¬MatchImplL (fun a => onAnswer (fun _ => .bool true) (matchImpl a)) := matchImpl_wrong (me1, st "f", .int 7) (fW [("lineno", .ok (.int 8))]) (by decide +kernel)
theorem matchImpl_wrong4 : ¬MatchImplL (fun a => skip "_normalize_filename" (matchImpl a)) := matchImpl_wrong (me1, st "f", .int 7) (fW) (by decide +kernel)
theorem matchImpl_wrong5 : ¬MatchImplL (fun a => reArg "fnmatch.fnmatch" List.reverse (matchImpl a)) := matchImpl_wrong (me1, st "f", .int 7) (fW) (by decide +kernel)
/-- `if not self.lineno` -/
theorem matchImpl_wrong6 : ¬MatchImplL (fun a => do let r ← matchImpl a; if (← truthM (← readP a.1 "lineno")) = true then return r else return .bool true) := matchImpl_wrong (me1, st "f", .int 7) (fW [("lineno", .ok (.int 0))]) (by decide +kernel)
theorem matchImpl_wrong7 : ¬MatchImplL (fun a => passes "TypeError" (matchImpl a)) := matchImpl_wrong (me1, st "f", .int 7) (fW [] [("fnmatch.fnmatch", [oops "TypeError"])]) (by decide +kernel)

def MatchFrameL (p : V × V × V → M V) : Prop := Obeys MatchFrameAt p
theorem matchFrame_wrong {p : V × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (matchFrame a w s0)) : ¬MatchFrameL p := not_obeys (f := matchFrame) (fun _ _ _ _ => matchFrame_iff) [] a w s0 d
/-- inclusive is not looked at. -/
theorem matchFrame_wrong1 : ¬MatchFrameL (fun a => do meth a.1 "_match_frame_impl" [a.2.1, a.2.2]) := matchFrame_wrong (me1, st "f", .int 7) (fW) (by decide +kernel)
theorem matchFrame_wrong2 : ¬MatchFrameL (fun a => do meth a.1 "_match_frame_impl" [a.2.1, a.2.2]) := matchFrame_wrong (me1, st "f", .int 7) (fW [("inclusive", no)]) (by decide +kernel)
/-- The answer is made a bool. -/
theorem matchFrame_wrong3 : ¬MatchFrameL (fun a => do let r ← truthM (← meth a.1 "_match_frame_impl" [a.2.1, a.2.2]); let i ← truthM (← readP a.1 "inclusive"); return .bool (r != !i)) := matchFrame_wrong (me1, st "f", .int 7) (fW [("inclusive", no)] [("_match_frame_impl", [.ok (.int 6)])]) (by decide +kernel)
theorem matchFrame_wrong4 : ¬MatchFrameL (fun a => giving "_match_frame_impl" (fun l => l.take 1) (matchFrame a)) := matchFrame_wrong (me1, st "f", .int 7) (fW) (by decide +kernel)
theorem matchFrame_wrong5 : ¬MatchFrameL (fun a => passes "TypeError" (matchFrame a)) := matchFrame_wrong (me1, st "f", .int 7) (fW [] [("_match_frame_impl", [.ok .none])]) (by decide +kernel)

def MatchTbL (p : V × V → M V) : Prop := Obeys MatchTbAt p
theorem matchTb_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (matchTb a w s0)) : ¬MatchTbL p := not_obeys (f := matchTb) (fun _ _ _ _ => matchTb_iff) [] a w s0 d
/-- The oldest frame -/
theorem matchTb_wrong1 : ¬MatchTbL (fun a => do let (f, l) ← unpackTwo (← getM a.2 (.int (-1))); meth a.1 "_match_frame" [f, l]) := matchTb_wrong (me1, frs) (fW [("all_frames", no)]) (by decide +kernel)
theorem matchTb_wrong2 : ¬MatchTbL (fun a => do let (f, l) ← unpackTwo (← getM a.2 (.int 0)); meth a.1 "_match_frame_impl" [f, l]) := matchTb_wrong (me1, frs) (fW [("all_frames", no)]) (by decide +kernel)
/-- inclusive is not looked at. -/
theorem matchTb_wrong3 : ¬MatchTbL (fun a => do let _ ← readP a.1 "all_frames"; let r ← anyOf (implOf a.1) (← iterM a.2); return .bool r) := matchTb_wrong (me1, frs) (fW [("inclusive", no)] [("_match_frame_impl", [no, yes])]) (by decide +kernel)
/-- The search goes on behind a hit. -/
theorem matchTb_wrong4 : ¬MatchTbL (fun a => do let r ← matchTb a; let _ ← implOf a.1 (V.list [st "h", .int 10]); return r) := matchTb_wrong (me1, frs) (fW [] [("_match_frame_impl", [no, yes, no])]) (by decide +kernel)
theorem matchTb_wrong5 : ¬MatchTbL (fun a => passes "RuntimeError" (matchTb a)) := matchTb_wrong (me1, frs) (fW [] [("_match_frame_impl", [oops "StopIteration"])]) (by decide +kernel)
/-- No frame -/
theorem matchTb_wrong6 : ¬MatchTbL (fun a => passes "IndexError" (matchTb a)) := matchTb_wrong (me1, .nil) (fW [("all_frames", no)]) (by decide +kernel)
theorem matchTb_wrong7 : ¬MatchTbL (fun a => do let r ← matchTb a; return .bool (!r.truth)) := matchTb_wrong (me1, .nil) (fW) (by decide +kernel)

def FilterMatchL (p : V × V → M V) : Prop := Obeys FilterMatchAt p
theorem filterMatch_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (filterMatch a w s0)) : ¬FilterMatchL p := not_obeys (f := filterMatch) (fun _ _ _ _ => filterMatch_iff) [] a w s0 d
/-- The domain is left out. -/
theorem filterMatch_wrong1 : ¬FilterMatchL (fun a => do let (_, _, tb, _) ← unpackFour a.2; meth a.1 "_match_traceback" [tb]) := filterMatch_wrong (me1, tr1) (fW) (by decide +kernel)
/-- == for != -/
theorem filterMatch_wrong2 : ¬FilterMatchL (fun a => do let (d, _, tb, _) ← unpackFour a.2; let r ← meth a.1 "_match_traceback" [tb]; let _ ← readP a.1 "domain"; let _ ← truthM (← readP a.1 "inclusive"); if (← truthM r) = true then return r else eqM d (← readP a.1 "domain")) := filterMatch_wrong (me1, tr1) (fW [("inclusive", no), ("domain", .ok (.int 0))] [("_match_traceback", [no])]) (by decide +kernel)
/-- The answer is made a bool. -/
theorem filterMatch_wrong3 : ¬FilterMatchL (fun a => do return .bool (← truthM (← filterMatch a))) := filterMatch_wrong (me1, tr1) (fW [] [("_match_traceback", [.ok (.int 0)])]) (by decide +kernel)
/-- `if self.domain`: 0 is taken as None. -/
theorem filterMatch_wrong4 : ¬FilterMatchL (fun a => do let (d, _, tb, _) ← unpackFour a.2; let r ← meth a.1 "_match_traceback" [tb]; let q ← readP a.1 "domain"; if (← truthM q) = true then do let _ ← readP a.1 "inclusive"; eqM d q else return r) := filterMatch_wrong (me1, tr1) (fW [("domain", .ok (.int 0))]) (by decide +kernel)
theorem filterMatch_wrong5 : ¬FilterMatchL (fun a => passes "ValueError" (filterMatch a)) := filterMatch_wrong (me1, .nil) (fW) (by decide +kernel)
theorem filterMatch_wrong6 : ¬FilterMatchL (fun a => giving "_match_traceback" (fun _ => [a.2]) (filterMatch a)) := filterMatch_wrong (me1, tr1) (fW) (by decide +kernel)

def DomInitL (p : V × V × V → M V) : Prop := Obeys DomInitAt p
theorem domInit_wrong {p : V × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (domInit a w s0)) : ¬DomInitL p := not_obeys (f := domInit) (fun _ _ _ _ => domInit_iff) [] a w s0 d
theorem domInit_wrong1 : ¬DomInitL (fun a => noSet "_domain" (domInit a)) := domInit_wrong (me1, .bool true, .int 5) (aW) (by decide +kernel)
theorem domInit_wrong2 : ¬DomInitL (fun a => skip "super().__init__" (domInit a)) := domInit_wrong (me1, .bool true, .int 5) (aW) (by decide +kernel)
theorem domInit_wrong3 : ¬DomInitL (fun a => domInit (a.1, a.2.2, a.2.1)) := domInit_wrong (me1, .bool true, .int 5) (aW) (by decide +kernel)
theorem domInit_wrong4 : ¬DomInitL (fun a => passes "TypeError" (domInit a)) := domInit_wrong (me1, .bool true, .int 5) (aW [] [("super().__init__", [oops "TypeError"])]) (by decide +kernel)

def DomGetL (p : V → M V) : Prop := Obeys DomGetAt p
theorem domGet_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (domGet a w s0)) : ¬DomGetL p := not_obeys (f := domGet) (fun _ _ _ _ => give_iff) [] a w s0 d
theorem domGet_wrong1 : ¬DomGetL (fun o => readP o "domain") := domGet_wrong me1 (fW) (by decide +kernel)
theorem domGet_wrong2 : ¬DomGetL (fun o => onAnswer (fun v => if v = .none then .int 0 else v) (domGet o)) := domGet_wrong me1 (fW [("_domain", .ok .none)]) (by decide +kernel)
theorem domGet_wrong3 : ¬DomGetL (fun o => passes "AttributeError" (domGet o)) := domGet_wrong me1 (fW [("_domain", oops "AttributeError")]) (by decide +kernel)

def DomMatchL (p : V × V → M V) : Prop := Obeys DomMatchAt p
theorem domMatch_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (domMatch a w s0)) : ¬DomMatchL p := not_obeys (f := domMatch) (fun _ _ _ _ => domMatch_iff) [] a w s0 d
theorem domMatch_wrong1 : ¬DomMatchL (fun a => attrAs "domain" "_domain" (domMatch a)) := domMatch_wrong (me1, tr1) (fW) (by decide +kernel)
/-- inclusive is not looked at. -/
theorem domMatch_wrong2 : ¬DomMatchL (fun a => do let (d, _, _, _) ← unpackFour a.2; let r ← eqM d (← readP a.1 "domain"); let _ ← truthM (← readP a.1 "inclusive"); return r) := domMatch_wrong (me1, tr1) (fW [("inclusive", no)]) (by decide +kernel)
/-- The answer is made a bool. -/
theorem domMatch_wrong3 : ¬DomMatchL (fun a => do return .bool (← truthM (← domMatch a))) := domMatch_wrong (me1, tr1) (fW [("domain", o 4)] [("==", [.ok (.int 6)])]) (by decide +kernel)
theorem domMatch_wrong4 : ¬DomMatchL (fun a => passes "ValueError" (domMatch a)) := domMatch_wrong (me1, .nil) (fW) (by decide +kernel)
/-- More than four members -/
theorem domMatch_wrong5 : ¬DomMatchL (fun a => match a.2 with | .cons d _ => do let r ← eqM d (← readP a.1 "domain"); xorNot a.1 r | _ => domMatch a) := domMatch_wrong (me1, V.list [.int 0, .int 1, .int 2, .int 3, .int 4]) (fW) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm
