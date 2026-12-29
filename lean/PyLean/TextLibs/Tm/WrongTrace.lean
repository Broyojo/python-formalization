import PyLean.TextLibs.Tm.Trace
import PyLean.TextLibs.Tm.WrongStats

/-! Lib/tracemalloc.py: the laws of Tm/Trace.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)

def frs : V := V.list [V.list [st "f", .int 8], V.list [st "g", .int 9], V.list [st "h", .int 10]]
def tr1 : V := V.list [.int 0, .int 1536, frs, .int 4]
def tA : List (String × A) := [("_frames", .ok frs), ("_total_nframe", .ok (.int 7)), ("total_nframe", .ok (.int 6)), ("_trace", .ok tr1), ("_traces", .ok (V.list [tr1, tr1])), ("_frame", .ok (V.list [st "f", .int 8])), ("domain", .ok (.int 0)), ("size", .ok (.int 9)), ("traceback", o 4), ("filename", .ok (st "f")), ("lineno", .ok (.int 8))]
def listOf (v : V) : List V := match v with | .dict (.cons _ (.cons _ (.cons l .nil))) => l.members.getD [] | _ => []

def TbInitL (p : V × V × Option V → M V) : Prop := Obeys TbInitAt p
theorem tbInit_wrong {p : V × V × Option V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbInit a w s0)) : ¬TbInitL p := not_obeys (f := tbInit) (fun _ _ _ _ => tbInit_iff) [] a w s0 d
theorem tbInit_wrong1 : ¬TbInitL (fun a => noSet "_frames" (tbInit a)) := tbInit_wrong (me1, frs, none) (aW) (by decide +kernel)
theorem tbInit_wrong2 : ¬TbInitL (fun a => noSet "_total_nframe" (tbInit a)) := tbInit_wrong (me1, frs, none) (aW) (by decide +kernel)
/-- The object is given. -/
theorem tbInit_wrong3 : ¬TbInitL (fun a => onAnswer (fun _ => a.1) (tbInit a)) := tbInit_wrong (me1, frs, none) (aW) (by decide +kernel)
theorem tbInit_wrong4 : ¬TbInitL (fun a => passes "AttributeError" (tbInit a)) := tbInit_wrong (me1, frs, none) (aW [] [("setattr", [oops "AttributeError"])]) (by decide +kernel)
/-- Not reversed -/
theorem tbInit_wrong5 : ¬TbInitL (fun a => do let _ ← call "Sequence.__init__" [a.1]; let l ← iterM a.2.1; initA a.1 [("_frames", V.list l), ("_total_nframe", dflt a.2.2 .none)]) := tbInit_wrong (me1, frs, none) (aW) (by decide +kernel)
/-- Another default -/
theorem tbInit_wrong6 : ¬TbInitL (fun a => tbInit (a.1, a.2.1, some (dflt a.2.2 (.int 0)))) := tbInit_wrong (me1, frs, none) (aW) (by decide +kernel)
theorem tbInit_wrong7 : ¬TbInitL (fun a => skip "Sequence.__init__" (tbInit a)) := tbInit_wrong (me1, frs, none) (aW) (by decide +kernel)
theorem tbInit_wrong8 : ¬TbInitL (fun a => passes "TypeError" (tbInit a)) := tbInit_wrong (me1, .none, none) (aW) (by decide +kernel)

def TbTotalL (p : V → M V) : Prop := Obeys TbTotalAt p
theorem tbTotal_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbTotal a w s0)) : ¬TbTotalL p := not_obeys (f := tbTotal) (fun _ _ _ _ => tbTotal_iff) [] a w s0 d
theorem tbTotal_wrong1 : ¬TbTotalL (fun o => readP o "total_nframe") := tbTotal_wrong me1 (aW tA) (by decide +kernel)
theorem tbTotal_wrong2 : ¬TbTotalL (fun o => onAnswer (fun v => if v = .none then .int 0 else v) (tbTotal o)) := tbTotal_wrong me1 (aW [("_total_nframe", .ok .none)]) (by decide +kernel)
/-- The number of the frames that are kept -/
theorem tbTotal_wrong3 : ¬TbTotalL (fun o => do return .int (← lenM (← readP o "_frames"))) := tbTotal_wrong me1 (aW tA) (by decide +kernel)
theorem tbTotal_wrong4 : ¬TbTotalL (fun o => passes "AttributeError" (tbTotal o)) := tbTotal_wrong me1 (aW [("_total_nframe", oops "AttributeError")]) (by decide +kernel)

def TbLenL (p : V → M V) : Prop := Obeys TbLenAt p
theorem tbLen_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbLen a w s0)) : ¬TbLenL p := not_obeys (f := tbLen) (fun _ _ _ _ => lenAt_iff) [] a w s0 d
theorem tbLen_wrong1 : ¬TbLenL (fun o => onAnswer (fun _ => .int 2) (lenAt "_frames" o)) := tbLen_wrong me1 (aW tA) (by decide +kernel)
theorem tbLen_wrong2 : ¬TbLenL (lenAt "_total_nframe") := tbLen_wrong me1 (aW tA) (by decide +kernel)
theorem tbLen_wrong3 : ¬TbLenL (fun o => passes "TypeError" (lenAt "_frames" o)) := tbLen_wrong me1 (aW [("_frames", .ok .none)]) (by decide +kernel)
theorem tbLen_wrong4 : ¬TbLenL (fun o => do return .int (← lenM o)) := tbLen_wrong me1 (aW tA) (by decide +kernel)

def TbItemL (p : Kinds × V × V → M V) : Prop := Obeys TbItemAt p
theorem tbItem_wrong {p : Kinds × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbItem a w s0)) : ¬TbItemL p := not_obeys (f := tbItem) (fun _ _ _ _ => itemOf_iff) [] a w s0 d
/-- A slice gives one object. -/
theorem tbItem_wrong1 : ¬TbItemL (fun a => do call "Frame" [← getK a.1 (← readP a.2.1 "_frames") a.2.2]) := tbItem_wrong (k0, me1, sliceW (.int 1) .none .none) (aW tA) (by decide +kernel)
/-- The tuple itself -/
theorem tbItem_wrong2 : ¬TbItemL (fun a => do getK a.1 (← readP a.2.1 "_frames") a.2.2) := tbItem_wrong (k0, me1, .int 1) (aW tA [("isinstance", [no])]) (by decide +kernel)
/-- A list for the tuple -/
theorem tbItem_wrong3 : ¬TbItemL (fun a => onAnswer (fun v => listV (v.members.getD [])) (tbItem a)) := tbItem_wrong (k0, me1, sliceW (.int 1) .none .none) (aW tA) (by decide +kernel)
/-- A StopIteration that is no RuntimeError -/
theorem tbItem_wrong4 : ¬TbItemL (fun a => do return V.list (← eachM (fun x => call "Frame" [x]) (← iterM (← getK a.1 (← readP a.2.1 "_frames") a.2.2)))) := tbItem_wrong (k0, me1, sliceW (.int 1) .none .none) (aW tA [("Frame", [oops "StopIteration"])]) (by decide +kernel)
theorem tbItem_wrong5 : ¬TbItemL (fun a => if a.2.2 = .int (-1) then tbItem (a.1, a.2.1, .int 0) else tbItem a) := tbItem_wrong (k0, me1, .int (-1)) (aW tA [("isinstance", [no])]) (by decide +kernel)
theorem tbItem_wrong6 : ¬TbItemL (fun a => passes "IndexError" (tbItem a)) := tbItem_wrong (k0, me1, .int 5) (aW tA [("isinstance", [no])]) (by decide +kernel)
/-- A float is made an int. -/
theorem tbItem_wrong7 : ¬TbItemL (fun a => if (fltOf a.2.2).isSome = true then tbItem (a.1, a.2.1, .int 1) else tbItem a) := tbItem_wrong (k0, me1, fltV (F64.ofBits 4609434218613702656)) (aW tA [("isinstance", [no])]) (by decide +kernel)
theorem tbItem_wrong8 : ¬TbItemL (fun a => tbItem ({ name := fun _ => cs "object" }, a.2)) := tbItem_wrong (k0, me1, .obj 9) (aW tA [("isinstance", [no])]) (by decide +kernel)
/-- KeyError for an index of a wrong type -/
theorem tbItem_wrong9 : ¬TbItemL (fun a => tryX (tbItem a) ["TypeError"] fun _ => raise (builtinX "KeyError" ["LookupError"] [])) := tbItem_wrong (k0, me1, rawV "bytes" (cs "x")) (aW tA [("isinstance", [no])]) (by decide +kernel)

def TbHasL (p : V × V → M V) : Prop := Obeys TbHasAt p
theorem tbHas_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbHas a w s0)) : ¬TbHasL p := not_obeys (f := tbHas) (fun _ _ _ _ => hasIn_iff) [] a w s0 d
/-- The object itself is looked for. -/
theorem tbHas_wrong1 : ¬TbHasL (fun a => do return .bool (← inM a.2 (← readP a.1 "_frames"))) := tbHas_wrong two' (aW tA) (by decide +kernel)
theorem tbHas_wrong2 : ¬TbHasL (fun a => do let l ← readP a.1 "_frames"; let x ← readP a.2 "_frame"; return .bool (← inM x l)) := tbHas_wrong two' (aW tA) (by decide +kernel)
theorem tbHas_wrong3 : ¬TbHasL (fun a => onAnswer (fun _ => .bool true) (hasIn "_frame" "_frames" a)) := tbHas_wrong two' (aW tA [("in", [no])]) (by decide +kernel)
theorem tbHas_wrong4 : ¬TbHasL (fun a => passes "TypeError" (hasIn "_frame" "_frames" a)) := tbHas_wrong two' (aW tA [("in", [oops "TypeError"])]) (by decide +kernel)

def TbHashL (p : V → M V) : Prop := Obeys TbHashAt p
theorem tbHash_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbHash a w s0)) : ¬TbHashL p := not_obeys (f := tbHash) (fun _ _ _ _ => hashAt_iff) [] a w s0 d
theorem tbHash_wrong1 : ¬TbHashL (fun o => readP o "_frames") := tbHash_wrong me1 (aW nA) (by decide +kernel)
/-- The hash of a tuple of it -/
theorem tbHash_wrong2 : ¬TbHashL (fun o => do call "hash" [V.list [← readP o "_frames"]]) := tbHash_wrong me1 (aW nA) (by decide +kernel)
theorem tbHash_wrong3 : ¬TbHashL (fun o => do call "hash" [o]) := tbHash_wrong me1 (aW nA) (by decide +kernel)
theorem tbHash_wrong4 : ¬TbHashL (fun o => passes "TypeError" (hashAt "_frames" o)) := tbHash_wrong me1 (aW nA [("hash", [oops "TypeError"])]) (by decide +kernel)

def TbEqL (p : V × V → M V) : Prop := Obeys TbEqAt p
theorem tbEq_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbEq a w s0)) : ¬TbEqL p := not_obeys (f := tbEq) (fun _ _ _ _ => eqOn_iff) [] a w s0 d
/-- Another class is compared too. -/
theorem tbEq_wrong1 : ¬TbEqL (fun a => sameBy a.1 a.2 ["_frames"]) := tbEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- False in the place of NotImplemented -/
theorem tbEq_wrong2 : ¬TbEqL (fun a => niAs (.bool false) (eqOn "Traceback" ["_frames"] a)) := tbEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- The answer of the last == is made a bool. -/
theorem tbEq_wrong3 : ¬TbEqL (fun a => do return .bool (← truthM (← eqOn "Traceback" ["_frames"] a))) := tbEq_wrong two' (aW (("_frames", o 4) :: nA) [("==", [o 5])]) (by decide +kernel)
theorem tbEq_wrong4 : ¬TbEqL (fun a => passes "ValueError" (eqOn "Traceback" ["_frames"] a)) := tbEq_wrong two' (aW nA [("==", [oops "ValueError"])]) (by decide +kernel)
/-- The sides are changed. -/
theorem tbEq_wrong5 : ¬TbEqL (fun a => ofClass "Traceback" a.2 (sameBy a.2 a.1 ["_frames"])) := tbEq_wrong two' (aW nA) (by decide +kernel)

def TbLtL (p : V × V → M V) : Prop := Obeys TbLtAt p
theorem tbLt_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbLt a w s0)) : ¬TbLtL p := not_obeys (f := tbLt) (fun _ _ _ _ => ltOn_iff) [] a w s0 d
theorem tbLt_wrong1 : ¬TbLtL (fun a => do ltM (← readP a.1 "_frames") (← readP a.2 "_frames")) := tbLt_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
theorem tbLt_wrong2 : ¬TbLtL (fun a => niAs (.bool false) (ltOn "Traceback" "_frames" a)) := tbLt_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- The other is less. -/
theorem tbLt_wrong3 : ¬TbLtL (fun a => ofClass "Traceback" a.2 do ltM (← readP a.2 "_frames") (← readP a.1 "_frames")) := tbLt_wrong two' (aW) (by decide +kernel)
theorem tbLt_wrong4 : ¬TbLtL (fun a => passes "TypeError" (ltOn "Traceback" "_frames" a)) := tbLt_wrong two' (aW nA [("<", [oops "TypeError"])]) (by decide +kernel)

def TbStrL (p : V → M V) : Prop := Obeys TbStrAt p
theorem tbStr_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbStr a w s0)) : ¬TbStrL p := not_obeys (f := tbStr) (fun _ _ _ _ => tbStr_iff) [] a w s0 d
/-- The most recent frame -/
theorem tbStr_wrong1 : ¬TbStrL (fun o => do return .str (← strM (← getM o (.int (-1))))) := tbStr_wrong me1 (aW tA [("[]", [o 5])]) (by decide +kernel)
theorem tbStr_wrong2 : ¬TbStrL (fun o => do return .str (← reprM (← getM o (.int 0)))) := tbStr_wrong me1 (aW tA [("[]", [o 5])]) (by decide +kernel)
/-- No text for no frame -/
theorem tbStr_wrong3 : ¬TbStrL (fun o => onAnswer (fun v => if v = .none then st "" else v) (passes "IndexError" (tbStr o))) := tbStr_wrong me1 (aW tA [("[]", [oops "IndexError"])]) (by decide +kernel)
theorem tbStr_wrong4 : ¬TbStrL (fun o => do getM o (.int 0)) := tbStr_wrong me1 (aW tA [("[]", [o 5])]) (by decide +kernel)

def TbReprL (p : V → M V) : Prop := Obeys TbReprAt p
theorem tbRepr_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbRepr a w s0)) : ¬TbReprL p := not_obeys (f := tbRepr) (fun _ _ _ _ => tbRepr_iff) [] a w s0 d
theorem tbRepr_wrong1 : ¬TbReprL (fun o => attrAs "total_nframe" "_total_nframe" (tbRepr o)) := tbRepr_wrong me1 (aW tA [("tuple", [.ok (V.list [.obj 5])])]) (by decide +kernel)
theorem tbRepr_wrong2 : ¬TbReprL (fun o => do let r ← tbRepr o; return r.cat " ") := tbRepr_wrong me1 (aW tA [("tuple", [.ok (V.list [.obj 5])])]) (by decide +kernel)
/-- A number of 0 is not shown. -/
theorem tbRepr_wrong3 : ¬TbReprL (fun o => do let t ← tupleT (← call "tuple" [o]); if (← truthM (← readP o "_total_nframe")) = true then do let n ← fmtM (← readP o "total_nframe"); return .str (cs "<Traceback " ++ (t ++ (cs " total_nframe=" ++ (n ++ cs ">")))) else return .str (cs "<Traceback " ++ (t ++ cs ">"))) := tbRepr_wrong me1 (aW (("_total_nframe", .ok (.int 0)) :: tA) [("tuple", [.ok (V.list [.obj 5])])]) (by decide +kernel)
/-- str() of the frames -/
theorem tbRepr_wrong4 : ¬TbReprL (fun o => do let l ← (do match (← call "tuple" [o]).members with | some l => return l | none => return [] : M (List V)); let t ← eachM strM l; let _ ← readP o "_total_nframe"; let n ← fmtM (← readP o "total_nframe"); return .str (cs "<Traceback " ++ (inPar t ++ (cs " total_nframe=" ++ (n ++ cs ">"))))) := tbRepr_wrong me1 (aW tA [("tuple", [.ok (V.list [.obj 5])])]) (by decide +kernel)
theorem tbRepr_wrong5 : ¬TbReprL (fun o => do let t ← tupleT (← call "tuple" [o]); let _ ← readP o "_total_nframe"; return .str (cs "<Traceback " ++ (t ++ cs " total_nframe=None>"))) := tbRepr_wrong me1 (aW (("_total_nframe", .ok .none) :: tA) [("tuple", [.ok (V.list [.obj 5])])]) (by decide +kernel)

def TbFormatL (p : V × Option V × Option V → M V) : Prop := Obeys TbFormatAt p
theorem tbFormat_wrong {p : V × Option V × Option V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tbFormat a w s0)) : ¬TbFormatL p := not_obeys (f := tbFormat) (fun _ _ _ _ => tbFormat_iff) [] a w s0 d
/-- limit is left out. -/
theorem tbFormat_wrong1 : ¬TbFormatL (fun a => tbFormat (a.1, none, a.2.2)) := tbFormat_wrong (me1, some (.int 2), none) (aW tA [("iter", [.ok (V.list [.obj 5, .obj 6])]), ("[]", [.ok (V.list [.obj 7])]), ("linecache.getline", [.ok (st " x = 1\n"), .ok (st "")])]) (by decide +kernel)
/-- The oldest ones for a limit above 0 -/
theorem tbFormat_wrong2 : ¬TbFormatL (fun a => reArg "[]" (fun l => match l with | [v, _] => [v, sliceW .none (.int 2) .none] | l => l) (tbFormat a)) := tbFormat_wrong (me1, some (.int 2), none) (aW tA [("iter", [.ok (V.list [.obj 5, .obj 6])]), ("[]", [.ok (V.list [.obj 7])]), ("linecache.getline", [.ok (st " x = 1\n"), .ok (st "")])]) (by decide +kernel)
/-- most_recent_first is left out. -/
theorem tbFormat_wrong3 : ¬TbFormatL (fun a => tbFormat (a.1, a.2.1, none)) := tbFormat_wrong (me1, none, some (.bool true)) (aW tA [("iter", [.ok (V.list [.obj 5, .obj 6])]), ("[]", [.ok (V.list [.obj 7])]), ("linecache.getline", [.ok (st " x = 1\n"), .ok (st "")])]) (by decide +kernel)
/-- Another default -/
theorem tbFormat_wrong4 : ¬TbFormatL (fun a => tbFormat (a.1, a.2.1, some (dflt a.2.2 (.bool true)))) := tbFormat_wrong (me1, none, none) (aW tA [("iter", [.ok (V.list [.obj 5, .obj 6])]), ("[]", [.ok (V.list [.obj 7])]), ("linecache.getline", [.ok (st " x = 1\n"), .ok (st "")])]) (by decide +kernel)
/-- No new list -/
theorem tbFormat_wrong5 : ¬TbFormatL (fun a => onAnswer inner (tbFormat a)) := tbFormat_wrong (me1, none, none) (aW tA [("iter", [.ok (V.list [.obj 5, .obj 6])]), ("[]", [.ok (V.list [.obj 7])]), ("linecache.getline", [.ok (st " x = 1\n"), .ok (st "")])]) (by decide +kernel)
theorem tbFormat_wrong6 : ¬TbFormatL (fun a => altered (fun c => if c.fn = cs "linecache.getline" then { c with args := c.args.take 1 } else c) (tbFormat a)) := tbFormat_wrong (me1, none, none) (aW tA [("iter", [.ok (V.list [.obj 5, .obj 6])]), ("[]", [.ok (V.list [.obj 7])]), ("linecache.getline", [.ok (st " x = 1\n"), .ok (st "")])]) (by decide +kernel)
/-- Without the lines of the source -/
theorem tbFormat_wrong7 : ¬TbFormatL (fun a => do let r ← tbFormat a; return refill r (V.list ((listOf r).filter fun x => x ≠ st "    x = 1"))) := tbFormat_wrong (me1, none, none) (aW tA [("iter", [.ok (V.list [.obj 5, .obj 6])]), ("[]", [.ok (V.list [.obj 7])]), ("linecache.getline", [.ok (st " x = 1\n"), .ok (st "")])]) (by decide +kernel)
/-- A limit of 0 is taken as None. -/
theorem tbFormat_wrong8 : ¬TbFormatL (fun a => tbFormat (a.1, if a.2.1 = some (.int 0) then none else a.2.1, a.2.2)) := tbFormat_wrong (me1, some (.int 0), none) (aW tA [("iter", [.ok (V.list [.obj 5, .obj 6])]), ("[]", [.ok (V.list [.obj 7])]), ("linecache.getline", [.ok (st " x = 1\n"), .ok (st "")])]) (by decide +kernel)
theorem tbFormat_wrong9 : ¬TbFormatL (fun a => passes "OSError" (tbFormat a)) := tbFormat_wrong (me1, none, none) (aW tA [("iter", [.ok (V.list [.obj 5, .obj 6])]), ("linecache.getline", [oops "OSError"])]) (by decide +kernel)

def ObjTbL (p : V → M V) : Prop := Obeys ObjTbAt p
theorem objTb_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (objTb a w s0)) : ¬ObjTbL p := not_obeys (f := objTb) (fun _ _ _ _ => objTb_iff) [] a w s0 d
theorem objTb_wrong1 : ¬ObjTbL (fun v => do call "_get_object_traceback" [v]) := objTb_wrong (.obj 3) (aW [] [("_get_object_traceback", [.ok frs])]) (by decide +kernel)
/-- A Traceback of None -/
theorem objTb_wrong2 : ¬ObjTbL (fun v => do call "Traceback" [← call "_get_object_traceback" [v]]) := objTb_wrong (.obj 3) (aW []) (by decide +kernel)
/-- No Traceback for no frames -/
theorem objTb_wrong3 : ¬ObjTbL (fun v => do let f ← call "_get_object_traceback" [v]; if (← truthM f) = true then call "Traceback" [f] else return .none) := objTb_wrong (.obj 3) (aW [] [("_get_object_traceback", [.ok .nil])]) (by decide +kernel)
theorem objTb_wrong4 : ¬ObjTbL (fun v => passes "ValueError" (objTb v)) := objTb_wrong (.obj 3) (aW [] [("_get_object_traceback", [oops "ValueError"])]) (by decide +kernel)

def TrInitL (p : V × V → M V) : Prop := Obeys TrInitAt p
theorem trInit_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (trInit a w s0)) : ¬TrInitL p := not_obeys (f := trInit) (fun _ _ _ _ => trInit_iff) [] a w s0 d
theorem trInit_wrong1 : ¬TrInitL (fun a => noSet "_trace" (trInit a)) := trInit_wrong (me1, tr1) (aW) (by decide +kernel)
/-- The object is given. -/
theorem trInit_wrong2 : ¬TrInitL (fun a => onAnswer (fun _ => a.1) (trInit a)) := trInit_wrong (me1, tr1) (aW) (by decide +kernel)
theorem trInit_wrong3 : ¬TrInitL (fun a => passes "AttributeError" (trInit a)) := trInit_wrong (me1, tr1) (aW [] [("setattr", [oops "AttributeError"])]) (by decide +kernel)
theorem trInit_wrong4 : ¬TrInitL (fun a => if a.2 = .none then return .none else trInit a) := trInit_wrong (me1, .none) (aW) (by decide +kernel)

def TrDomainL (p : V → M V) : Prop := Obeys TrDomainAt p
theorem trDomain_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (trDomain a w s0)) : ¬TrDomainL p := not_obeys (f := trDomain) (fun _ _ _ _ => fieldAt_iff) [] a w s0 d
theorem trDomain_wrong1 : ¬TrDomainL (fieldAt "_trace" 1) := trDomain_wrong me1 (aW [("_frame", .ok (V.list [st "f", .int 8])), ("_trace", .ok (V.list [.int 0, .int 9]))]) (by decide +kernel)
theorem trDomain_wrong2 : ¬TrDomainL (fun o => passes "IndexError" (fieldAt "_trace" 0 o)) := trDomain_wrong me1 (aW [("_trace", .ok .nil)]) (by decide +kernel)
/-- A tuple is asked. -/
theorem trDomain_wrong3 : ¬TrDomainL (fun o => do let v ← readP o "_trace"; call "[]" [v, .int 0]) := trDomain_wrong me1 (aW [("_trace", .ok (V.list [st "f", .int 8]))]) (by decide +kernel)
theorem trDomain_wrong4 : ¬TrDomainL (fun o => passes "TypeError" (fieldAt "_trace" 0 o)) := trDomain_wrong me1 (aW [("_trace", .ok .none)]) (by decide +kernel)

def TrSizeL (p : V → M V) : Prop := Obeys TrSizeAt p
theorem trSize_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (trSize a w s0)) : ¬TrSizeL p := not_obeys (f := trSize) (fun _ _ _ _ => fieldAt_iff) [] a w s0 d
theorem trSize_wrong1 : ¬TrSizeL (fieldAt "_trace" 0) := trSize_wrong me1 (aW [("_frame", .ok (V.list [st "f", .int 8])), ("_trace", .ok (V.list [.int 0, .int 9]))]) (by decide +kernel)
theorem trSize_wrong2 : ¬TrSizeL (fun o => passes "IndexError" (fieldAt "_trace" 1 o)) := trSize_wrong me1 (aW [("_trace", .ok .nil)]) (by decide +kernel)
/-- A tuple is asked. -/
theorem trSize_wrong3 : ¬TrSizeL (fun o => do let v ← readP o "_trace"; call "[]" [v, .int 1]) := trSize_wrong me1 (aW [("_trace", .ok (V.list [st "f", .int 8]))]) (by decide +kernel)
theorem trSize_wrong4 : ¬TrSizeL (fun o => passes "TypeError" (fieldAt "_trace" 1 o)) := trSize_wrong me1 (aW [("_trace", .ok .none)]) (by decide +kernel)

def TrTbL (p : V → M V) : Prop := Obeys TrTbAt p
theorem trTb_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (trTb a w s0)) : ¬TrTbL p := not_obeys (f := trTb) (fun _ _ _ _ => trTb_iff) [] a w s0 d
/-- The number of all frames is left out. -/
theorem trTb_wrong1 : ¬TrTbL (fun o => reArg "Traceback" (fun l => l.take 1) (trTb o)) := trTb_wrong me1 (aW tA) (by decide +kernel)
/-- One tuple for the arguments -/
theorem trTb_wrong2 : ¬TrTbL (fun o => do call "Traceback" [← getM (← readP o "_trace") (sliceW (.int 2) .none .none)]) := trTb_wrong me1 (aW tA) (by decide +kernel)
theorem trTb_wrong3 : ¬TrTbL (fun o => do call "Traceback" (← Hs.starM (← getM (← readP o "_trace") (sliceW (.int 1) .none .none)))) := trTb_wrong me1 (aW tA) (by decide +kernel)
theorem trTb_wrong4 : ¬TrTbL (fun o => do getM (← readP o "_trace") (.int 2)) := trTb_wrong me1 (aW tA) (by decide +kernel)
theorem trTb_wrong5 : ¬TrTbL (fun o => passes "TypeError" (trTb o)) := trTb_wrong me1 (aW [("_trace", .ok .none)]) (by decide +kernel)

def TrEqL (p : V × V → M V) : Prop := Obeys TrEqAt p
theorem trEq_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (trEq a w s0)) : ¬TrEqL p := not_obeys (f := trEq) (fun _ _ _ _ => eqOn_iff) [] a w s0 d
/-- Another class is compared too. -/
theorem trEq_wrong1 : ¬TrEqL (fun a => sameBy a.1 a.2 ["_trace"]) := trEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- False in the place of NotImplemented -/
theorem trEq_wrong2 : ¬TrEqL (fun a => niAs (.bool false) (eqOn "Trace" ["_trace"] a)) := trEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- The answer of the last == is made a bool. -/
theorem trEq_wrong3 : ¬TrEqL (fun a => do return .bool (← truthM (← eqOn "Trace" ["_trace"] a))) := trEq_wrong two' (aW (("_trace", o 4) :: nA) [("==", [o 5])]) (by decide +kernel)
theorem trEq_wrong4 : ¬TrEqL (fun a => passes "ValueError" (eqOn "Trace" ["_trace"] a)) := trEq_wrong two' (aW nA [("==", [oops "ValueError"])]) (by decide +kernel)
/-- The sides are changed. -/
theorem trEq_wrong5 : ¬TrEqL (fun a => ofClass "Trace" a.2 (sameBy a.2 a.1 ["_trace"])) := trEq_wrong two' (aW nA) (by decide +kernel)

def TrHashL (p : V → M V) : Prop := Obeys TrHashAt p
theorem trHash_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (trHash a w s0)) : ¬TrHashL p := not_obeys (f := trHash) (fun _ _ _ _ => hashAt_iff) [] a w s0 d
theorem trHash_wrong1 : ¬TrHashL (fun o => readP o "_trace") := trHash_wrong me1 (aW nA) (by decide +kernel)
/-- The hash of a tuple of it -/
theorem trHash_wrong2 : ¬TrHashL (fun o => do call "hash" [V.list [← readP o "_trace"]]) := trHash_wrong me1 (aW nA) (by decide +kernel)
theorem trHash_wrong3 : ¬TrHashL (fun o => do call "hash" [o]) := trHash_wrong me1 (aW nA) (by decide +kernel)
theorem trHash_wrong4 : ¬TrHashL (fun o => passes "TypeError" (hashAt "_trace" o)) := trHash_wrong me1 (aW nA [("hash", [oops "TypeError"])]) (by decide +kernel)

def TrStrL (p : V → M V) : Prop := Obeys TrStrAt p
theorem trStr_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (trStr a w s0)) : ¬TrStrL p := not_obeys (f := trStr) (fun _ _ _ _ => trStr_iff) [] a w s0 d
theorem trStr_wrong1 : ¬TrStrL (fun o => reArg "_format_size" (fun l => match l with | [z, _] => [z, .bool true] | l => l) (trStr o)) := trStr_wrong me1 (aW tA) (by decide +kernel)
theorem trStr_wrong2 : ¬TrStrL (fun o => attrAs "size" "domain" (trStr o)) := trStr_wrong me1 (aW tA) (by decide +kernel)
theorem trStr_wrong3 : ¬TrStrL (fun o => do let z ← strM (← call "_format_size" [← readP o "size", .bool false]); let t ← strM (← readP o "traceback"); return .str (t ++ (cs ": " ++ z))) := trStr_wrong me1 (aW tA) (by decide +kernel)
theorem trStr_wrong4 : ¬TrStrL (fun o => passes "TypeError" (trStr o)) := trStr_wrong me1 (aW tA [("_format_size", [oops "TypeError"])]) (by decide +kernel)

def TrReprL (p : V → M V) : Prop := Obeys TrReprAt p
theorem trRepr_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (trRepr a w s0)) : ¬TrReprL p := not_obeys (f := trRepr) (fun _ _ _ _ => trRepr_iff) [] a w s0 d
theorem trRepr_wrong1 : ¬TrReprL (fun o => reArg "_format_size" (fun l => match l with | [z, _] => [z, .bool true] | l => l) (trRepr o)) := trRepr_wrong me1 (aW tA) (by decide +kernel)
theorem trRepr_wrong2 : ¬TrReprL (fun o => attrAs "domain" "size" (trRepr o)) := trRepr_wrong me1 (aW tA) (by decide +kernel)
theorem trRepr_wrong3 : ¬TrReprL (fun o => reArg "repr" id (do let r ← trRepr o; return r.cat ">")) := trRepr_wrong me1 (aW tA) (by decide +kernel)
/-- %s for %r -/
theorem trRepr_wrong4 : ¬TrReprL (fun o => do let d ← strM (← readP o "domain"); let z ← strM (← call "_format_size" [← readP o "size", .bool false]); let t ← strM (← readP o "traceback"); return .str (cs "<Trace domain=" ++ (d ++ (cs " size=" ++ (z ++ (cs ", traceback=" ++ (t ++ cs ">"))))))) := trRepr_wrong me1 (aW tA) (by decide +kernel)
theorem trRepr_wrong5 : ¬TrReprL (fun o => passes "TypeError" (trRepr o)) := trRepr_wrong me1 (aW tA [("_format_size", [oops "TypeError"])]) (by decide +kernel)

def TsInitL (p : V × V → M V) : Prop := Obeys TsInitAt p
theorem tsInit_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tsInit a w s0)) : ¬TsInitL p := not_obeys (f := tsInit) (fun _ _ _ _ => tsInit_iff) [] a w s0 d
theorem tsInit_wrong1 : ¬TsInitL (fun a => noSet "_traces" (tsInit a)) := tsInit_wrong (me1, frs) (aW) (by decide +kernel)
/-- The object is given. -/
theorem tsInit_wrong2 : ¬TsInitL (fun a => onAnswer (fun _ => a.1) (tsInit a)) := tsInit_wrong (me1, frs) (aW) (by decide +kernel)
theorem tsInit_wrong3 : ¬TsInitL (fun a => passes "AttributeError" (tsInit a)) := tsInit_wrong (me1, frs) (aW [] [("setattr", [oops "AttributeError"])]) (by decide +kernel)
theorem tsInit_wrong4 : ¬TsInitL (fun a => skip "Sequence.__init__" (tsInit a)) := tsInit_wrong (me1, frs) (aW) (by decide +kernel)
theorem tsInit_wrong5 : ¬TsInitL (fun a => do let _ ← call "Sequence.__init__" [a.1]; let l ← reversedM a.2; initA a.1 [("_traces", V.list l)]) := tsInit_wrong (me1, frs) (aW) (by decide +kernel)

def TsLenL (p : V → M V) : Prop := Obeys TsLenAt p
theorem tsLen_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tsLen a w s0)) : ¬TsLenL p := not_obeys (f := tsLen) (fun _ _ _ _ => lenAt_iff) [] a w s0 d
theorem tsLen_wrong1 : ¬TsLenL (fun o => onAnswer (fun _ => .int 3) (lenAt "_traces" o)) := tsLen_wrong me1 (aW tA) (by decide +kernel)
theorem tsLen_wrong2 : ¬TsLenL (lenAt "_trace") := tsLen_wrong me1 (aW tA) (by decide +kernel)
theorem tsLen_wrong3 : ¬TsLenL (fun o => passes "TypeError" (lenAt "_traces" o)) := tsLen_wrong me1 (aW [("_traces", .ok .none)]) (by decide +kernel)
theorem tsLen_wrong4 : ¬TsLenL (fun o => do return .int (← lenM o)) := tsLen_wrong me1 (aW tA) (by decide +kernel)

def TsItemL (p : Kinds × V × V → M V) : Prop := Obeys TsItemAt p
theorem tsItem_wrong {p : Kinds × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tsItem a w s0)) : ¬TsItemL p := not_obeys (f := tsItem) (fun _ _ _ _ => itemOf_iff) [] a w s0 d
/-- A slice gives one object. -/
theorem tsItem_wrong1 : ¬TsItemL (fun a => do call "Trace" [← getK a.1 (← readP a.2.1 "_traces") a.2.2]) := tsItem_wrong (k0, me1, sliceW (.int 1) .none .none) (aW tA) (by decide +kernel)
/-- The tuple itself -/
theorem tsItem_wrong2 : ¬TsItemL (fun a => do getK a.1 (← readP a.2.1 "_traces") a.2.2) := tsItem_wrong (k0, me1, .int 1) (aW tA [("isinstance", [no])]) (by decide +kernel)
/-- A list for the tuple -/
theorem tsItem_wrong3 : ¬TsItemL (fun a => onAnswer (fun v => listV (v.members.getD [])) (tsItem a)) := tsItem_wrong (k0, me1, sliceW (.int 1) .none .none) (aW tA) (by decide +kernel)
/-- A StopIteration that is no RuntimeError -/
theorem tsItem_wrong4 : ¬TsItemL (fun a => do return V.list (← eachM (fun x => call "Trace" [x]) (← iterM (← getK a.1 (← readP a.2.1 "_traces") a.2.2)))) := tsItem_wrong (k0, me1, sliceW (.int 1) .none .none) (aW tA [("Trace", [oops "StopIteration"])]) (by decide +kernel)
theorem tsItem_wrong5 : ¬TsItemL (fun a => if a.2.2 = .int (-1) then tsItem (a.1, a.2.1, .int 0) else tsItem a) := tsItem_wrong (k0, me1, .int (-1)) (aW tA [("isinstance", [no])]) (by decide +kernel)
theorem tsItem_wrong6 : ¬TsItemL (fun a => passes "IndexError" (tsItem a)) := tsItem_wrong (k0, me1, .int 5) (aW tA [("isinstance", [no])]) (by decide +kernel)
/-- A float is made an int. -/
theorem tsItem_wrong7 : ¬TsItemL (fun a => if (fltOf a.2.2).isSome = true then tsItem (a.1, a.2.1, .int 1) else tsItem a) := tsItem_wrong (k0, me1, fltV (F64.ofBits 4609434218613702656)) (aW tA [("isinstance", [no])]) (by decide +kernel)
theorem tsItem_wrong8 : ¬TsItemL (fun a => tsItem ({ name := fun _ => cs "object" }, a.2)) := tsItem_wrong (k0, me1, .obj 9) (aW tA [("isinstance", [no])]) (by decide +kernel)
/-- KeyError for an index of a wrong type -/
theorem tsItem_wrong9 : ¬TsItemL (fun a => tryX (tsItem a) ["TypeError"] fun _ => raise (builtinX "KeyError" ["LookupError"] [])) := tsItem_wrong (k0, me1, rawV "bytes" (cs "x")) (aW tA [("isinstance", [no])]) (by decide +kernel)

def TsHasL (p : V × V → M V) : Prop := Obeys TsHasAt p
theorem tsHas_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tsHas a w s0)) : ¬TsHasL p := not_obeys (f := tsHas) (fun _ _ _ _ => hasIn_iff) [] a w s0 d
/-- The object itself is looked for. -/
theorem tsHas_wrong1 : ¬TsHasL (fun a => do return .bool (← inM a.2 (← readP a.1 "_traces"))) := tsHas_wrong two' (aW tA) (by decide +kernel)
theorem tsHas_wrong2 : ¬TsHasL (fun a => do let l ← readP a.1 "_traces"; let x ← readP a.2 "_trace"; return .bool (← inM x l)) := tsHas_wrong two' (aW tA) (by decide +kernel)
theorem tsHas_wrong3 : ¬TsHasL (fun a => onAnswer (fun _ => .bool true) (hasIn "_trace" "_traces" a)) := tsHas_wrong two' (aW tA [("in", [no])]) (by decide +kernel)
theorem tsHas_wrong4 : ¬TsHasL (fun a => passes "TypeError" (hasIn "_trace" "_traces" a)) := tsHas_wrong two' (aW tA [("in", [oops "TypeError"])]) (by decide +kernel)

def TsEqL (p : V × V → M V) : Prop := Obeys TsEqAt p
theorem tsEq_wrong {p : V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tsEq a w s0)) : ¬TsEqL p := not_obeys (f := tsEq) (fun _ _ _ _ => eqOn_iff) [] a w s0 d
/-- Another class is compared too. -/
theorem tsEq_wrong1 : ¬TsEqL (fun a => sameBy a.1 a.2 ["_traces"]) := tsEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- False in the place of NotImplemented -/
theorem tsEq_wrong2 : ¬TsEqL (fun a => niAs (.bool false) (eqOn "_Traces" ["_traces"] a)) := tsEq_wrong two' (aW nA [("isinstance", [no])]) (by decide +kernel)
/-- The answer of the last == is made a bool. -/
theorem tsEq_wrong3 : ¬TsEqL (fun a => do return .bool (← truthM (← eqOn "_Traces" ["_traces"] a))) := tsEq_wrong two' (aW (("_traces", o 4) :: nA) [("==", [o 5])]) (by decide +kernel)
theorem tsEq_wrong4 : ¬TsEqL (fun a => passes "ValueError" (eqOn "_Traces" ["_traces"] a)) := tsEq_wrong two' (aW nA [("==", [oops "ValueError"])]) (by decide +kernel)
/-- The sides are changed. -/
theorem tsEq_wrong5 : ¬TsEqL (fun a => ofClass "_Traces" a.2 (sameBy a.2 a.1 ["_traces"])) := tsEq_wrong two' (aW nA) (by decide +kernel)

def TsReprL (p : V → M V) : Prop := Obeys TsReprAt p
theorem tsRepr_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (tsRepr a w s0)) : ¬TsReprL p := not_obeys (f := tsRepr) (fun _ _ _ _ => tsRepr_iff) [] a w s0 d
theorem tsRepr_wrong1 : ¬TsReprL (fun o => do let r ← tsRepr o; return r.cat ">") := tsRepr_wrong me1 (aW [] [("len", [.ok (.int 3)])]) (by decide +kernel)
/-- Of the attribute, not of self -/
theorem tsRepr_wrong2 : ¬TsReprL (fun o => do let n ← lenM (← readP o "_traces"); return .str (cs "<Traces len=" ++ (Bd.num n ++ cs ">"))) := tsRepr_wrong me1 (aW tA [("len", [.ok (.int 3)])]) (by decide +kernel)
theorem tsRepr_wrong3 : ¬TsReprL (fun o => passes "TypeError" (tsRepr o)) := tsRepr_wrong me1 (aW [] [("len", [oops "TypeError"])]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm
