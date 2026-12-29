import PyLean.TextLibs.Xr.Values
import PyLean.TextLibs.Pyd.DocBaseWrong

/-! The laws of escape, the exceptions, DateTime and Binary for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-- The law At for a method without arguments, and for a function of one -/
def L0 (At : World → S → R V → Prop) (p : M V) : Prop := ∀ w s, At w s (p w s)
def L1 (At : V → World → S → R V → Prop) (p : V → M V) : Prop := ∀ v w s, At v w s (p v w s)
theorem no0 {At : World → S → R V → Prop} {p m : M V} (h : ∀ {w s y}, At w s y ↔ y = m w s) (ns w s) (d : look ns (p w s) ≠ look ns (m w s)) : ¬L0 At p := fun L => law_wrong (fun _ _ _ => h) ns w s d (L w s)
theorem no1 {At : V → World → S → R V → Prop} {p m : V → M V} (h : ∀ {v w s y}, At v w s y ↔ y = m v w s) (v ns w s) (d : look ns (p v w s) ≠ look ns (m v w s)) : ¬L1 At p := fun L => law_wrong (fun _ _ _ => h) ns w s d (L v w s)
/-- m with an error that is of none of the bases b -/
def rebased (b : String) (m : M V) : M V := fun w s => match m w s with | (.error e, s) => (.error { e with mro := e.mro.filter (· != cs b) }, s) | r => r
/-- m that does not see what the state has under names that begin with p -/
def unseen (p : String) (m : M V) : M V := fun w s => m w { s with attrs := fun n => if (cs p).isPrefixOf n then none else s.attrs n }
/-- The function that empties the dict p in its place, where the body makes a new one -/
def emptied (p : String) (m : M V) : M V := fun w s => match m w s with | (r, t) => (r, { t with attrs := fun n => if n = cs ("the dict " ++ p) then s.attrs n else t.attrs n })

/-- The four are set, args is the empty tuple, and nothing else changes. -/
def ProtocolInitLaw (p : V → V → V → V → M V) : Prop := ∀ url errcode errmsg headers w s, p url errcode errmsg headers w s =
  (.ok .none, s.put [(cs "self.args", Dt.tupleV []), (cs "self.url", url), (cs "self.errcode", errcode), (cs "self.errmsg", errmsg), (cs "self.headers", headers)])
/-- Other named arguments are not looked at. -/
def FaultInitLaw (p : V → V → List (T × V) → M V) : Prop := ∀ code text extra w s, p code text extra w s = (.ok .none, s.put [(cs "self.args", Dt.tupleV []), (cs "self.faultCode", code), (cs "self.faultString", text)])
def dateInitA (value : Option V) : M V := dateInit (value.getD (.int 0))
def DateInitLaw (p : Option V → M V) : Prop := ∀ value v, Arg value (.int 0) v → ∀ w s, DateInitAt v w s (p value w s)
def binaryInitA (data : Option V) : M V := binaryInit (data.getD .none)
def BinaryInitLaw (p : Option V → M V) : Prop := ∀ data d, Arg data .none d → ∀ w s, BinaryInitAt d w s (p data w s)
def DateTypeLaw (p : V → M V) : Prop := ∀ data w s, p data w s = w.ask "datetime.strptime" [data, st "%Y%m%dT%H:%M:%S"] s
def ValuesHere : Prop := L1 EscapeAt escape ∧ ProtocolInitLaw protocolInit ∧ L0 ProtocolReprAt protocolRepr ∧ FaultInitLaw faultInit ∧ L0 FaultReprAt faultRepr
theorem valuesHere : ValuesHere := ⟨fun _ _ _ => escape_iff.2 rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => protocolRepr_iff.2 rfl, fun _ _ _ _ _ => rfl, fun _ _ => faultRepr_iff.2 rfl⟩
def DatesHere : Prop := L1 IsoAt isoFormat ∧ L1 StrftimeAt strftime ∧ DateInitLaw dateInitA ∧ L1 ComparableAt comparable ∧
  (L1 (CompareAt .lt) (compare .lt) ∧ L1 (CompareAt .le) (compare .le) ∧ L1 (CompareAt .gt) (compare .gt) ∧ L1 (CompareAt .ge) (compare .ge) ∧ L1 (CompareAt .eq) (compare .eq)) ∧
  L0 TimetupleAt timetuple ∧ L0 (fun _ => DateStrAt) dateStr ∧ L0 DateReprAt dateRepr ∧ L1 DateDecodeAt dateDecode ∧ L1 DateEncodeAt dateEncode ∧ L1 MakeDateAt makeDate ∧ DateTypeLaw dateType
theorem dateInit_here : DateInitLaw dateInitA := fun _ _ h _ _ => by rw [arg_iff.1 h]; exact dateInit_iff.2 rfl
theorem datesHere : DatesHere := ⟨fun _ _ _ => iso_iff.2 rfl, fun _ _ _ => strftime_iff.2 rfl, dateInit_here, fun _ _ _ => comparable_iff.2 rfl,
  ⟨fun _ _ _ => compare_iff.2 rfl, fun _ _ _ => compare_iff.2 rfl, fun _ _ _ => compare_iff.2 rfl, fun _ _ _ => compare_iff.2 rfl, fun _ _ _ => compare_iff.2 rfl⟩,
  fun _ _ => timetuple_iff.2 rfl, fun w _ => (dateStr_iff (w := w)).2 rfl, fun _ _ => dateRepr_iff.2 rfl, fun _ _ _ => dateDecode_iff.2 rfl, fun _ _ _ => dateEncode_iff.2 rfl, fun _ _ _ => makeDate_iff.2 rfl, fun _ _ _ => rfl⟩
def BinariesHere : Prop := BinaryInitLaw binaryInitA ∧ L0 BinaryStrAt binaryStr ∧ L1 BinaryEqAt binaryEq ∧ L1 BinaryDecodeAt binaryDecode ∧ L1 BinaryEncodeAt binaryEncode ∧ L1 MakeBinaryAt makeBinary
theorem binaryInit_here : BinaryInitLaw binaryInitA := fun _ _ h _ _ => by rw [arg_iff.1 h]; exact binaryInit_iff.2 rfl
theorem binariesHere : BinariesHere := ⟨binaryInit_here, fun _ _ => binaryStr_iff.2 rfl, fun _ _ _ => binaryEq_iff.2 rfl, fun _ _ _ => binaryDecode_iff.2 rfl, fun _ _ _ => binaryEncode_iff.2 rfl, fun _ _ _ => makeBinary_iff.2 rfl⟩

abbrev ok (v : V) : Except X V := .ok v
def err : Except X V := .error (builtinX "ValueError" [] [])
def yes : Except X V := .ok (.bool true)
def no : Except X V := .ok (.bool false)

/-! ### escape -/
/-- & is replaced last. -/
theorem escape_wrong1 : ¬L1 EscapeAt (fun v => do replaceV 38 (cs "&amp;") (← replaceV 62 (cs "&gt;") (← replaceV 60 (cs "&lt;") v))) := no1 escape_iff (st "<") [] (tell []) (have_ []) (by decide +kernel)
/-- > is left as it is. -/
theorem escape_wrong2 : ¬L1 EscapeAt (fun v => do replaceV 60 (cs "&lt;") (← replaceV 38 (cs "&amp;") v)) := no1 escape_iff (st ">") [] (tell []) (have_ []) (by decide +kernel)
/-- As html.escape -/
theorem escape_wrong3 : ¬L1 EscapeAt (fun v => do replaceV 34 (cs "&quot;") (← escape v)) := no1 escape_iff (st "\"") [] (tell []) (have_ []) (by decide +kernel)
/-- `str(s)` first -/
theorem escape_wrong4 : ¬L1 EscapeAt (fun v => do escape (.str (← strM v))) := no1 escape_iff (.int 5) [] (tell []) (have_ []) (by decide +kernel)

/-! ### ProtocolError and Fault -/
theorem protocolInit_wrong {p} (d : look ["self.args", "self.url", "self.errcode", "self.errmsg", "self.headers"] (p (st "u") (.int 404) (st "m") (.dict .nil) (tell []) (have_ [])) ≠
    look ["self.args", "self.url", "self.errcode", "self.errmsg", "self.headers"] (protocolInit (st "u") (.int 404) (st "m") (.dict .nil) (tell []) (have_ []))) : ¬ProtocolInitLaw p := fun L => off _ (L _ _ _ _ _ _) d
/-- The arguments go on to Exception.__init__. -/
theorem protocolInit_wrong1 : ¬ProtocolInitLaw (fun u c m h => do let _ ← protocolInit u c m h; set "self.args" (Dt.tupleV [u, c, m, h]); return .none) := protocolInit_wrong (by decide +kernel)
theorem protocolInit_wrong2 : ¬ProtocolInitLaw (fun u c m h => protocolInit u m c h) := protocolInit_wrong (by decide +kernel)
/-- The headers are not kept. -/
theorem protocolInit_wrong3 : ¬ProtocolInitLaw (fun u c m _ => protocolInit u c m .none) := protocolInit_wrong (by decide +kernel)
def pe : S := have_ [("self.__class__.__name__", st "Sub"), ("self.url", .obj 1), ("self.errcode", .int 404), ("self.errmsg", st "m")]
def protocolText (c u e m : M T) : M V := do let c ← c; let u ← u; let e ← e; let m ← m; return .str (cs "<" ++ (c ++ (cs " for " ++ (u ++ (cs ": " ++ (e ++ (cs " " ++ (m ++ cs ">"))))))))
def pa (n : String) : M V := ownA n "ProtocolError"
def className : M V := getA (cs "self.__class__.__name__")
theorem protocolRepr_wrong1 : ¬L0 ProtocolReprAt (protocolText (do strM (← className)) (do reprM (← pa "self.url")) (do strM (← pa "self.errcode")) (do strM (← pa "self.errmsg"))) := no0 protocolRepr_iff [] (tell [ok (st "u")]) pe (by decide +kernel)
/-- All attributes are read before the first is written. -/
theorem protocolRepr_wrong2 : ¬L0 ProtocolReprAt (do let c ← className; let u ← pa "self.url"; let e ← pa "self.errcode"; let m ← pa "self.errmsg"; protocolText (strM c) (strM u) (strM e) (strM m)) :=
  no0 protocolRepr_iff [] (tell [err]) (have_ [("self.__class__.__name__", st "Sub"), ("self.url", .obj 1)]) (by decide +kernel)
/-- The name of the class does not follow a subclass. -/
theorem protocolRepr_wrong3 : ¬L0 ProtocolReprAt (protocolText (return cs "ProtocolError") (do strM (← pa "self.url")) (do strM (← pa "self.errcode")) (do strM (← pa "self.errmsg"))) := no0 protocolRepr_iff [] (tell [ok (st "u")]) pe (by decide +kernel)
theorem protocolRepr_wrong4 : ¬L0 ProtocolReprAt (protocolText (do strM (← className)) (do strM (← pa "self.url")) (do strM (← pa "self.errmsg")) (do strM (← pa "self.errcode"))) := no0 protocolRepr_iff [] (tell [ok (st "u")]) pe (by decide +kernel)
theorem faultInit_wrong {p} (d : look ["self.args", "self.faultCode", "self.faultString", "self.x"] (p (.int 4) (st "m") [(cs "x", .int 1)] (tell []) (have_ [])) ≠
    look ["self.args", "self.faultCode", "self.faultString", "self.x"] (faultInit (.int 4) (st "m") [(cs "x", .int 1)] (tell []) (have_ []))) : ¬FaultInitLaw p := fun L => off _ (L _ _ _ _ _) d
theorem faultInit_wrong1 : ¬FaultInitLaw (fun c m x => do let _ ← faultInit c m x; set "self.args" (Dt.tupleV [c, m]); return .none) := faultInit_wrong (by decide +kernel)
/-- The other named arguments become attributes. -/
theorem faultInit_wrong2 : ¬FaultInitLaw (fun c m x => do puts (x.map fun a => (cs "self." ++ a.1, a.2)); faultInit c m x) := faultInit_wrong (by decide +kernel)
theorem faultInit_wrong3 : ¬FaultInitLaw (fun c m x => faultInit m c x) := faultInit_wrong (by decide +kernel)
def fe : S := have_ [("self.__class__.__name__", st "Sub"), ("self.faultCode", st "c"), ("self.faultString", st "m")]
def faultText (c n t : M T) : M V := do let c ← c; let n ← n; let t ← t; return .str (cs "<" ++ (c ++ (cs " " ++ (n ++ (cs ": " ++ (t ++ cs ">"))))))
def fa (n : String) : M V := ownA n "Fault"
theorem faultRepr_wrong1 : ¬L0 FaultReprAt (faultText (do strM (← className)) (do strM (← fa "self.faultCode")) (do strM (← fa "self.faultString"))) := no0 faultRepr_iff [] (tell []) fe (by decide +kernel)
theorem faultRepr_wrong2 : ¬L0 FaultReprAt (faultText (do strM (← className)) (do reprM (← fa "self.faultCode")) (do reprM (← fa "self.faultString"))) := no0 faultRepr_iff [] (tell []) fe (by decide +kernel)
theorem faultRepr_wrong3 : ¬L0 FaultReprAt (faultText (return cs "Fault") (do strM (← fa "self.faultCode")) (do reprM (← fa "self.faultString"))) := no0 faultRepr_iff [] (tell []) fe (by decide +kernel)
/-- Without a faultString the answer is a text all the same. -/
theorem faultRepr_wrong4 : ¬L0 FaultReprAt (fun w s => match faultRepr w s with | (.error e, s) => if e.is "AttributeError" then (.ok (st "<Fault>"), s) else (.error e, s) | x => x) := no0 faultRepr_iff [] (tell []) (have_ [("self.__class__.__name__", st "Fault")]) (by decide +kernel)

/-! ### _iso8601_format and _strftime -/
def dtW : World := tell [ok (.obj 2), ok (.obj 3), ok (st "2024-01-02T03:04:05")]
/-- The time zone stays. -/
theorem iso_wrong1 : ¬L1 IsoAt isoText := no1 iso_iff (.obj 1) [] dtW (have_ []) (by decide +kernel)
/-- isoformat writes microseconds too. -/
theorem iso_wrong2 : ¬L1 IsoAt (fun v => do if (← method ".tzinfo" v []) ≠ .none then do replaceV 45 [] (← method "isoformat" (← method "replace" v [] [(cs "tzinfo", .none)]) []) else replaceV 45 [] (← method "isoformat" v [])) :=
  no1 iso_iff (.obj 1) [] dtW (have_ []) (by decide +kernel)
/-- The colons go too. -/
theorem iso_wrong3 : ¬L1 IsoAt (fun v => do replaceV 58 [] (← isoFormat v)) := no1 iso_iff (.obj 1) [] dtW (have_ []) (by decide +kernel)
/-- The object without a time zone is not the one that is written. -/
theorem iso_wrong4 : ¬L1 IsoAt (fun v => do if (← method ".tzinfo" v []) ≠ .none then do let _ ← method "replace" v [] [(cs "tzinfo", .none)]; isoText v else isoText v) := no1 iso_iff (.obj 1) [] dtW (have_ []) (by decide +kernel)
def six : V := Dt.tupleV [.int 2024, .int 1, .int 2, .int 3, .int 4, .int 5]
def seven : V := Dt.tupleV [.int 2024, .int 1, .int 2, .int 3, .int 4, .int 5, .int 6]
def otherTime (v : V) (now later : M V) : M V := isA false v (cls "datetime") (isoFormat v) (isA (tupleOf v).isSome v (Dt.tupleV [cls "tuple", cls "struct_time"]) (stamp v) (ifZero v now later))
/-- A datetime is no special case. -/
theorem strftime_wrong1 : ¬L1 StrftimeAt (fun v => isA (tupleOf v).isSome v (Dt.tupleV [cls "tuple", cls "struct_time"]) (stamp v) (ifZero v (do stamp (← call "time.localtime" [← call "time.time"])) (do stamp (← call "time.localtime" [v])))) :=
  no1 strftime_iff (.obj 1) [] (tell [yes]) (have_ []) (by decide +kernel)
/-- UTC in the place of the local time -/
theorem strftime_wrong2 : ¬L1 StrftimeAt (fun v => otherTime v (do stamp (← call "time.gmtime" [← call "time.time"])) (do stamp (← call "time.gmtime" [v]))) := no1 strftime_iff (.int 5) [] (tell [ok six]) (have_ []) (by decide +kernel)
/-- 0 is 1970. -/
theorem strftime_wrong3 : ¬L1 StrftimeAt (fun v => otherTime v (do stamp (← call "time.localtime" [v])) (do stamp (← call "time.localtime" [v]))) := no1 strftime_iff (.int 0) [] (tell [ok (.int 7), ok six]) (have_ []) (by decide +kernel)
/-- A tuple is written whole. -/
theorem strftime_wrong4 : ¬L1 StrftimeAt (fun v => match tupleOf v with | some l => fieldsM places l 0 [] | none => strftime v) := no1 strftime_iff seven [] (tell []) (have_ []) (by decide +kernel)
/-- The year is not filled up to four places. -/
theorem strftime_wrong5 : ¬L1 StrftimeAt (fun v => match tupleOf v with | some l => fieldsM ((1, []) :: places.tail) (l.take 6) 0 [] | none => strftime v) := no1 strftime_iff (Dt.tupleV [.int 24, .int 1, .int 2, .int 3, .int 4, .int 5]) [] (tell []) (have_ []) (by decide +kernel)
/-- Too few numbers are filled up with 0. -/
theorem strftime_wrong6 : ¬L1 StrftimeAt (fun v => match tupleOf v with | some l => fieldsM places ((l ++ List.replicate 6 (V.int 0)).take 6) 0 [] | none => strftime v) := no1 strftime_iff (Dt.tupleV [.int 24]) [] (tell []) (have_ []) (by decide +kernel)
/-- A DateTime that the module has made is named without the module. -/
theorem strftime_wrong7 : ¬L1 StrftimeAt (fun v => tryX (strftime v) ["TypeError"] fun _ => raise (typeX (cs "format argument 1: %d requires a real number, not DateTime"))) :=
  no1 strftime_iff (Dt.tupleV [V.list [cls "DateTime", st "x"], .int 1, .int 2, .int 3, .int 4, .int 5]) [] (tell []) (have_ []) (by decide +kernel)

/-! ### DateTime -/
theorem dateInit_wrong {p : Option V → M V} (x : Option V) (w s) (d : look ["self.value"] (p x w s) ≠ look ["self.value"] (dateInitA x w s)) : ¬DateInitLaw p := fun L => law_wrong (fun _ _ _ => dateInit_iff) _ w s d (L x _ (arg_iff.2 rfl) w s)
theorem dateInit_wrong1 : ¬DateInitLaw (fun v => dateInit (v.getD .none)) := dateInit_wrong none (tell [ok (.int 7), ok six]) (have_ []) (by decide +kernel)
/-- A text is no special case. -/
theorem dateInit_wrong2 : ¬DateInitLaw (fun v => do set "self.value" (← strftime (v.getD (.int 0))); return .none) := dateInit_wrong (some (st "x")) (tell [ok six]) (have_ []) (by decide +kernel)
/-- An empty text is taken for no value. -/
theorem dateInit_wrong3 : ¬DateInitLaw (fun v => dateInitA (if v = some (st "") then none else v)) := dateInit_wrong (some (st "")) (tell [ok (.int 7), ok six]) (have_ []) (by decide +kernel)
theorem dateInit_wrong4 : ¬DateInitLaw (fun v => do set "self.value" (v.getD (.int 0)); return .none) := dateInit_wrong (some six) (tell []) (have_ []) (by decide +kernel)
def dv : S := have_ [("self.__class__.__name__", st "DateTime"), ("self.value", st "b")]
def swapped (f : V → M V) (v : V) : M V := do let r ← f v; match tupleOf r with | some [a, b] => return Dt.tupleV [b, a] | _ => return r
theorem comparable_wrong1 : ¬L1 ComparableAt (swapped comparable) := no1 comparable_iff (st "a") [] (tell []) dv (by decide +kernel)
/-- A datetime is asked for first. -/
theorem comparable_wrong2 : ¬L1 ComparableAt (fun o => isA false o (cls "datetime") (do let s ← dt "self.value"; return Dt.tupleV [s, ← isoFormat o]) (comparable o)) := no1 comparable_iff (.obj 1) [] (tell [yes, ok (st "a")]) dv (by decide +kernel)
/-- The text of a date is read as one. -/
theorem comparable_wrong3 : ¬L1 ComparableAt (fun o => if isStr o = true then (do return Dt.tupleV [← call "self.timetuple", o]) else comparable o) := no1 comparable_iff (st "a") [] (tell []) dv (by decide +kernel)
/-- What cannot be compared raises. -/
theorem comparable_wrong4 : ¬L1 ComparableAt (fun o => if known o = true ∧ ¬isStr o = true then raise (typeX (cs "Can't compare")) else comparable o) := no1 comparable_iff (.int 5) [] (tell []) dv (by decide +kernel)
/-- `other.timetuple()` is asked before that of self. -/
theorem comparable_wrong5 : ¬L1 ComparableAt (fun o => isA false o (cls "DateTime") (comparable o) (isA false o (cls "datetime") (comparable o) (isA (isStr o) o (cls "str") (comparable o) (do
    if (← call "hasattr" [o, st "timetuple"]).truth = true then do let b ← call "timetuple" [o]; return Dt.tupleV [← call "self.timetuple", b] else return Dt.tupleV [me, notImpl])))) :=
  no1 comparable_iff (.obj 1) [] (tell [no, no, no, yes, ok (.int 1), ok (.int 2)]) dv (by decide +kernel)
/-- A DateTime that _datetime has made is no DateTime. -/
theorem comparable_wrong6 : ¬L1 ComparableAt (fun o => if isMade o = true then return Dt.tupleV [me, notImpl] else comparable o) := no1 comparable_iff (made "DateTime" (st "b")) [] (tell [yes, ok (st "b")]) dv (by decide +kernel)
def pairW (a b : V) (l : List A := []) : World := tell (ok (Dt.tupleV [a, b]) :: l)
/-- False in the place of NotImplemented -/
def falseFor (o : Op) (x : V) : M V := do if (← compare o x) = notImpl then return .bool false else compare o x
def flat (o : Op) (x : V) : M V := do cmpM o (← dt "self.value") x
/-- NotImplemented is compared as any other value. -/
def always (o : Op) (x : V) : M V := do let (a, b) ← duoM (← call "self.make_comparable" [x]); cmpM o a b
theorem lt_wrong1 : ¬L1 (CompareAt .lt) (compare .le) := no1 compare_iff (.obj 1) [] (pairW (st "a") (st "a")) dv (by decide +kernel)
theorem lt_wrong2 : ¬L1 (CompareAt .lt) (compare .gt) := no1 compare_iff (.obj 1) [] (pairW (st "a") (st "b")) dv (by decide +kernel)
theorem lt_wrong3 : ¬L1 (CompareAt .lt) (falseFor .lt) := no1 compare_iff (.obj 1) [] (pairW me notImpl) dv (by decide +kernel)
theorem lt_wrong4 : ¬L1 (CompareAt .lt) (flat .lt) := no1 compare_iff (.obj 1) [] (pairW (st "a") (st "b")) dv (by decide +kernel)
theorem le_wrong1 : ¬L1 (CompareAt .le) (compare .lt) := no1 compare_iff (.obj 1) [] (pairW (st "a") (st "a")) dv (by decide +kernel)
theorem le_wrong2 : ¬L1 (CompareAt .le) (falseFor .le) := no1 compare_iff (.obj 1) [] (pairW me notImpl) dv (by decide +kernel)
theorem le_wrong3 : ¬L1 (CompareAt .le) (always .le) := no1 compare_iff (.obj 1) [] (pairW me notImpl) dv (by decide +kernel)
theorem gt_wrong1 : ¬L1 (CompareAt .gt) (compare .ge) := no1 compare_iff (.obj 1) [] (pairW (st "a") (st "a")) dv (by decide +kernel)
theorem gt_wrong2 : ¬L1 (CompareAt .gt) (compare .lt) := no1 compare_iff (.obj 1) [] (pairW (st "a") (st "b")) dv (by decide +kernel)
theorem gt_wrong3 : ¬L1 (CompareAt .gt) (falseFor .gt) := no1 compare_iff (.obj 1) [] (pairW me notImpl) dv (by decide +kernel)
theorem ge_wrong1 : ¬L1 (CompareAt .ge) (compare .gt) := no1 compare_iff (.obj 1) [] (pairW (st "a") (st "a")) dv (by decide +kernel)
theorem ge_wrong2 : ¬L1 (CompareAt .ge) (falseFor .ge) := no1 compare_iff (.obj 1) [] (pairW me notImpl) dv (by decide +kernel)
theorem ge_wrong3 : ¬L1 (CompareAt .ge) (always .ge) := no1 compare_iff (.obj 1) [] (pairW me notImpl) dv (by decide +kernel)
theorem eq_wrong1 : ¬L1 (CompareAt .eq) (falseFor .eq) := no1 compare_iff (.obj 1) [] (pairW me notImpl) dv (by decide +kernel)
theorem eq_wrong2 : ¬L1 (CompareAt .eq) (flat .eq) := no1 compare_iff (.obj 1) [] (pairW (st "a") (st "a")) dv (by decide +kernel)
/-- An answer that is no bool is made one. -/
theorem eq_wrong3 : ¬L1 (CompareAt .eq) (fun x => do return .bool (← compare .eq x).truth) := no1 compare_iff (.obj 1) [] (pairW (.obj 2) (.obj 3) [ok (.int 5)]) dv (by decide +kernel)
theorem timetuple_wrong1 : ¬L0 TimetupleAt (do call "time.strptime" [← dt "self.value", st "%Y-%m-%dT%H:%M:%S"]) := no0 timetuple_iff [] (tell []) dv (by decide +kernel)
theorem timetuple_wrong2 : ¬L0 TimetupleAt (do call "time.strptime" [format_, ← dt "self.value"]) := no0 timetuple_iff [] (tell []) dv (by decide +kernel)
/-- A text that is no date gives None. -/
theorem timetuple_wrong3 : ¬L0 TimetupleAt (fun w s => match timetuple w s with | (.error e, s) => if e.is "ValueError" then (.ok .none, s) else (.error e, s) | x => x) := no0 timetuple_iff [] (tell [err]) dv (by decide +kernel)
theorem dateStr_wrong1 : ¬L0 (fun _ => DateStrAt) (do return .str (← reprM (← dt "self.value"))) := no0 (fun {w _ _} => dateStr_iff (w := w)) [] (tell []) dv (by decide +kernel)
/-- `str(self.value)` -/
theorem dateStr_wrong2 : ¬L0 (fun _ => DateStrAt) (do return .str (← strM (← dt "self.value"))) := no0 (fun {w _ _} => dateStr_iff (w := w)) [] (tell []) (have_ [("self.value", .int 5)]) (by decide +kernel)
/-- "" when there is no value -/
theorem dateStr_wrong3 : ¬L0 (fun _ => DateStrAt) (fun _ s => (.ok ((s.attrs (cs "self.value")).getD (st "")), s)) := no0 (fun {w _ _} => dateStr_iff (w := w)) [] (tell []) (have_ []) (by decide +kernel)
def dateText (who : M V) (v : M T) (f : Int → T) : M V := do
  let c ← className; let x ← dt "self.value"; let i ← number (← call "id" [← who]); let c ← strM c; let _ := x; let v ← v
  return .str (cs "<" ++ (c ++ (cs " " ++ (v ++ (cs " at " ++ (f i ++ cs ">"))))))
/-- 0x is left out. -/
theorem dateRepr_wrong1 : ¬L0 DateReprAt (dateText (return me) (do reprM (← dt "self.value")) fun i => (hexText i).drop 2) := no0 dateRepr_iff [] (tell [ok (.int 255)]) dv (by decide +kernel)
theorem dateRepr_wrong2 : ¬L0 DateReprAt (dateText (return me) (do strM (← dt "self.value")) hexText) := no0 dateRepr_iff [] (tell [ok (.int 255)]) dv (by decide +kernel)
/-- The id of the value -/
theorem dateRepr_wrong3 : ¬L0 DateReprAt (dateText (dt "self.value") (do reprM (← dt "self.value")) hexText) := no0 dateRepr_iff [] (tell [ok (.int 255)]) dv (by decide +kernel)
/-- Digits of base 10 -/
theorem dateRepr_wrong4 : ¬L0 DateReprAt (dateText (return me) (do reprM (← dt "self.value")) Bd.num) := no0 dateRepr_iff [] (tell [ok (.int 255)]) dv (by decide +kernel)
theorem dateDecode_wrong1 : ¬L1 DateDecodeAt (fun d => do set "self.value" (.str (← strM d)); return .none) := no1 dateDecode_iff (st " a ") ["self.value"] (tell []) dv (by decide +kernel)
/-- The value is kept as it is. -/
theorem dateDecode_wrong2 : ¬L1 DateDecodeAt (fun d => do set "self.value" d; return .none) := no1 dateDecode_iff (.int 5) ["self.value"] (tell []) dv (by decide +kernel)
/-- Spaces are taken away only on the right. -/
theorem dateDecode_wrong3 : ¬L1 DateDecodeAt (fun d => do set "self.value" (.str ((← strM d).reverse.dropWhile UnicodeObj.isSpace).reverse); return .none) := no1 dateDecode_iff (st " a ") ["self.value"] (tell []) dv (by decide +kernel)
theorem dateDecode_wrong4 : ¬L1 DateDecodeAt (fun d => do let _ ← dateDecode d; dt "self.value") := no1 dateDecode_iff (st "a") ["self.value"] (tell []) dv (by decide +kernel)
/-- The value is read before the first piece is written. -/
theorem dateEncode_wrong1 : ¬L1 DateEncodeAt (fun o => do let v ← dt "self.value"; let _ ← write o (st "<value><dateTime.iso8601>"); let _ ← write o v; let _ ← write o (st "</dateTime.iso8601></value>\n"); return .none) :=
  no1 dateEncode_iff (.obj 1) [] (tell []) (have_ []) (by decide +kernel)
theorem dateEncode_wrong2 : ¬L1 DateEncodeAt (fun o => do let _ ← write o (st "<value><dateTime.iso8601>"); let _ ← write o (← dt "self.value"); let _ ← write o (st "</dateTime.iso8601></value>"); return .none) :=
  no1 dateEncode_iff (.obj 1) [] (tell []) dv (by decide +kernel)
theorem dateEncode_wrong3 : ¬L1 DateEncodeAt (fun o => do let _ ← write o (st "<value><dateTime>"); let _ ← write o (← dt "self.value"); let _ ← write o (st "</dateTime></value>\n"); return .none) := no1 dateEncode_iff (.obj 1) [] (tell []) dv (by decide +kernel)
/-- The text is escaped. -/
theorem dateEncode_wrong4 : ¬L1 DateEncodeAt (fun o => do let _ ← write o (st "<value><dateTime.iso8601>"); let _ ← write o (← escape (← dt "self.value")); let _ ← write o (st "</dateTime.iso8601></value>\n"); return .none) :=
  no1 dateEncode_iff (.obj 1) [] (tell []) (have_ [("self.value", st "&")]) (by decide +kernel)
def nowW : World := tell [ok (.int 7), ok six]
/-- No DateTime() is made for the time now. -/
theorem makeDate_wrong1 : ¬L1 MakeDateAt (fun d => do return made "DateTime" (.str (Bd.strip (← strM d)))) := no1 makeDate_iff (st "a") [] nowW (have_ []) (by decide +kernel)
/-- `DateTime(data)` -/
theorem makeDate_wrong2 : ¬L1 MakeDateAt (fun d => do let _ ← strftime (.int 0); return made "DateTime" d) := no1 makeDate_iff (st " a") [] nowW (have_ []) (by decide +kernel)
theorem makeDate_wrong3 : ¬L1 MakeDateAt (fun d => do let _ ← strftime (.int 0); return .str (Bd.strip (← strM d))) := no1 makeDate_iff (st "a") [] nowW (have_ []) (by decide +kernel)
theorem dateType_wrong {p} (w : World) (d : look [] (p (st "a") w (have_ [])) ≠ look [] (dateType (st "a") w (have_ []))) : ¬DateTypeLaw p := fun L => off [] (L _ _ _) d
theorem dateType_wrong1 : ¬DateTypeLaw (fun d => call "datetime.strptime" [d, st "%Y-%m-%dT%H:%M:%S"]) := dateType_wrong (tell []) (by decide +kernel)
theorem dateType_wrong2 : ¬DateTypeLaw (fun d => call "datetime.strptime" [format_, d]) := dateType_wrong (tell []) (by decide +kernel)
/-- `time.strptime` -/
theorem dateType_wrong3 : ¬DateTypeLaw (fun d => call "time.strptime" [d, format_]) := dateType_wrong (tell []) (by decide +kernel)
/-- A text that is no date is given back. -/
theorem dateType_wrong4 : ¬DateTypeLaw (fun d w s => match dateType d w s with | (.error e, s) => if e.is "ValueError" then (.ok d, s) else (.error e, s) | x => x) := dateType_wrong (tell [err]) (by decide +kernel)

/-! ### Binary -/
theorem binaryInit_wrong {p : Option V → M V} (x : Option V) (w s) (d : look ["self.data"] (p x w s) ≠ look ["self.data"] (binaryInitA x w s)) : ¬BinaryInitLaw p := fun L => law_wrong (fun _ _ _ => binaryInit_iff) _ w s d (L x _ (arg_iff.2 rfl) w s)
/-- No data is kept as None. -/
theorem binaryInit_wrong1 : ¬BinaryInitLaw (fun x => if x.getD .none = .none then (do set "self.data" .none; return .none) else binaryInitA x) := binaryInit_wrong none (tell []) (have_ []) (by decide +kernel)
/-- A bytearray is not copied. -/
theorem binaryInit_wrong2 : ¬BinaryInitLaw (fun x => if (rawOf (x.getD .none)).isSome = true then (do set "self.data" (x.getD .none); return .none) else binaryInitA x) := binaryInit_wrong (some (arrayV (cs "a"))) (tell []) (have_ []) (by decide +kernel)
/-- A text is taken for its characters. -/
theorem binaryInit_wrong3 : ¬BinaryInitLaw (fun x => match x with | some (.str t) => do set "self.data" (bytesV t); return .none | x => binaryInitA x) := binaryInit_wrong (some (st "a")) (tell []) (have_ []) (by decide +kernel)
/-- `isinstance(data, bytes)`, without bytearray -/
theorem binaryInit_wrong4 : ¬BinaryInitLaw (fun x => match x with | some (.cons (.meth n) l) => if n = cs "bytearray" then raise (noBytes n) else binaryInitA (some (.cons (.meth n) l)) | x => binaryInitA x) :=
  binaryInit_wrong (some (arrayV (cs "a"))) (tell []) (have_ []) (by decide +kernel)
def bd (t : T) : S := have_ [("self.__class__.__name__", st "Binary"), ("self.data", bytesV t)]
/-- Bytes from 128 on are an error. -/
theorem binaryStr_wrong1 : ¬L0 BinaryStrAt (do asciiOf (← bn)) := no0 binaryStr_iff [] (tell []) (bd [233]) (by decide +kernel)
/-- They are left out. -/
theorem binaryStr_wrong2 : ¬L0 BinaryStrAt (do match ← binaryStr with | .str t => return .str (t.filter (· < 128)) | v => return v) := no0 binaryStr_iff [] (tell []) (bd [97, 233]) (by decide +kernel)
theorem binaryStr_wrong3 : ¬L0 BinaryStrAt (do let d ← bn; match rawOf d with | some t => return .str (cs "b'" ++ (t ++ cs "'")) | none => binaryStr) := no0 binaryStr_iff [] (tell []) (bd [97]) (by decide +kernel)
/-- Only a Binary can be equal. -/
theorem binaryEq_wrong1 : ¬L1 BinaryEqAt (fun o => isA false o (cls "Binary") (do let o ← (if o = me then bn else call ".data" [o]); eqRaw (← bn) o) (return .bool false)) := no1 binaryEq_iff (bytesV (cs "a")) [] (tell []) (bd (cs "a")) (by decide +kernel)
/-- The Binary itself is compared with the data. -/
theorem binaryEq_wrong2 : ¬L1 BinaryEqAt (fun o => do eqRaw (← bn) o) := no1 binaryEq_iff (.obj 1) [] (tell [yes, ok (bytesV (cs "a"))]) (bd (cs "a")) (by decide +kernel)
/-- The own data is read before that of the other. -/
theorem binaryEq_wrong3 : ¬L1 BinaryEqAt (fun o => isA false o (cls "Binary") (do let d ← bn; let o ← (if o = me then bn else call ".data" [o]); eqRaw d o) (do eqRaw (← bn) o)) := no1 binaryEq_iff (.obj 1) [] (tell [yes, err]) (have_ []) (by decide +kernel)
theorem binaryEq_wrong4 : ¬L1 BinaryEqAt (fun o => do match ← binaryEq o with | .bool b => return .bool (!b) | v => return v) := no1 binaryEq_iff (bytesV (cs "a")) [] (tell []) (bd (cs "a")) (by decide +kernel)
/-- A Binary that _binary has made is no Binary. -/
theorem binaryEq_wrong5 : ¬L1 BinaryEqAt (fun o => if isMade o = true then (do let _ ← bn; return .bool false) else binaryEq o) := no1 binaryEq_iff (made "Binary" (bytesV (cs "a"))) [] (tell [yes, ok (bytesV (cs "a"))]) (bd (cs "a")) (by decide +kernel)
theorem binaryDecode_wrong1 : ¬L1 BinaryDecodeAt (fun d => do set "self.data" (← call "base64.b64decode" [d]); return .none) := no1 binaryDecode_iff (bytesV (cs "YQ")) ["self.data"] (tell []) (bd []) (by decide +kernel)
theorem binaryDecode_wrong2 : ¬L1 BinaryDecodeAt (fun d => do let _ ← binaryDecode d; bn) := no1 binaryDecode_iff (bytesV (cs "YQ")) ["self.data"] (tell [ok (bytesV (cs "a"))]) (bd []) (by decide +kernel)
/-- What cannot be decoded is kept as it is. -/
theorem binaryDecode_wrong3 : ¬L1 BinaryDecodeAt (fun d w s => match binaryDecode d w s with | (.error _, s) => (.ok .none, s.put [(cs "self.data", d)]) | x => x) := no1 binaryDecode_iff (bytesV (cs "Y")) ["self.data"] (tell [err]) (bd []) (by decide +kernel)
def b64 (a z : String) (f : V → M V) (o : V) : M V := do let _ ← write o (st a); let e ← call "base64.encodebytes" [← bn]; let _ ← write o (← f e); let _ ← write o (st z); return .none
def encW : World := tell [ok .none, ok (bytesV (cs "YQ==\n"))]
theorem binaryEncode_wrong1 : ¬L1 BinaryEncodeAt (b64 "<value><base64>" "</base64></value>\n" asciiOf) := no1 binaryEncode_iff (.obj 1) [] encW (bd (cs "a")) (by decide +kernel)
/-- The bytes are written and not their text. -/
theorem binaryEncode_wrong2 : ¬L1 BinaryEncodeAt (b64 "<value><base64>\n" "</base64></value>\n" fun e => return e) := no1 binaryEncode_iff (.obj 1) [] encW (bd (cs "a")) (by decide +kernel)
/-- The data is encoded before the first piece is written. -/
theorem binaryEncode_wrong3 : ¬L1 BinaryEncodeAt (fun o => do
    let e ← call "base64.encodebytes" [← bn]; let _ ← write o (st "<value><base64>\n"); let _ ← write o (← asciiOf e); let _ ← write o (st "</base64></value>\n"); return .none) := no1 binaryEncode_iff (.obj 1) [] encW (bd (cs "a")) (by decide +kernel)
theorem binaryEncode_wrong4 : ¬L1 BinaryEncodeAt (b64 "<value><base64>\n" "</base64></value>" asciiOf) := no1 binaryEncode_iff (.obj 1) [] encW (bd (cs "a")) (by decide +kernel)
/-- `except UnicodeError` does not take the error of decode. -/
theorem binaryEncode_wrong5 : ¬L1 BinaryEncodeAt (fun o => rebased "UnicodeError" (binaryEncode o)) := no1 binaryEncode_iff (.obj 1) [] (tell [ok .none, ok (bytesV [200])]) (bd (cs "a")) (by decide +kernel)
/-- The data stays in base 64. -/
theorem makeBinary_wrong1 : ¬L1 MakeBinaryAt (fun d => return made "Binary" d) := no1 makeBinary_iff (bytesV (cs "YQ")) [] (tell [ok (bytesV (cs "a"))]) (have_ []) (by decide +kernel)
theorem makeBinary_wrong2 : ¬L1 MakeBinaryAt (fun d => call "base64.decodebytes" [d]) := no1 makeBinary_iff (bytesV (cs "YQ")) [] (tell [ok (bytesV (cs "a"))]) (have_ []) (by decide +kernel)
/-- What cannot be decoded is an empty Binary. -/
theorem makeBinary_wrong3 : ¬L1 MakeBinaryAt (fun d w s => match makeBinary d w s with | (.error _, s) => (.ok (made "Binary" (bytesV [])), s) | x => x) := no1 makeBinary_iff (bytesV (cs "Y")) [] (tell [err]) (have_ []) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
