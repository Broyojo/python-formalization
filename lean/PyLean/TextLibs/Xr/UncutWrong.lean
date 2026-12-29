import PyLean.TextLibs.Xr.ProxyWrong

/-! CPython cuts the name of the class in the AttributeError for a missing attribute at 100 bytes of UTF-8 (Objects/object.c:1875, `%.100s`). For each function whose law has such an error: the wrong function that puts the full name there. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-- The error for the missing attribute n with the name of the class in full -/
def fullOwn (n : String) (c : T) : X := builtinX "AttributeError" [] (cs "'" ++ (c ++ (cs "' object has no attribute '" ++ (cs (n.drop 5).toString ++ cs "'"))))
/-- m, but with the full name of the class when the attribute n is missing -/
def uncut (n : String) (m : M V) : M V := fun w s => match m w s with
  | (.error e, t) => (.error (if e = noOwn n (ownClass "" t) then fullOwn n (ownClass "" t) else e), t)
  | r => r
/-- 99 bytes and then a character of two bytes, which is not cut in the middle -/
def longName : T := List.replicate 99 97 ++ [233]
def longS (l : List (String × V) := []) : S := have_ (("self.__class__.__name__", .str longName) :: l)
/-- What is left of the name: 99 bytes, as the last character does not fit -/
theorem longName_cut : Dt.cut100 longName = List.replicate 99 97 := by decide +kernel
theorem hundred_stay : Dt.cut100 (List.replicate 100 97) = List.replicate 100 97 ∧ Dt.cut100 (List.replicate 101 97) = List.replicate 100 97 ∧ Dt.cut100 (List.replicate 98 97 ++ [233]) = List.replicate 98 97 ++ [233] := by decide +kernel

/-! ### ProtocolError, Fault, DateTime, Binary -/
theorem protocolRepr_uncut : ¬L0 ProtocolReprAt (uncut "self.url" protocolRepr) := no0 protocolRepr_iff [] (tell []) longS (by decide +kernel)
theorem faultRepr_uncut : ¬L0 FaultReprAt (uncut "self.faultCode" faultRepr) := no0 faultRepr_iff [] (tell []) longS (by decide +kernel)
theorem comparable_uncut : ¬L1 ComparableAt fun v => uncut "self.value" (comparable v) := no1 comparable_iff (st "a") [] (tell []) longS (by decide +kernel)
theorem timetuple_uncut : ¬L0 TimetupleAt (uncut "self.value" timetuple) := no0 timetuple_iff [] (tell []) longS (by decide +kernel)
theorem dateStr_uncut : ¬L0 (fun _ => DateStrAt) (uncut "self.value" dateStr) := no0 (fun {w _ _} => dateStr_iff (w := w)) [] (tell []) longS (by decide +kernel)
theorem dateRepr_uncut : ¬L0 DateReprAt (uncut "self.value" dateRepr) := no0 dateRepr_iff [] (tell []) longS (by decide +kernel)
theorem dateEncode_uncut : ¬L1 DateEncodeAt fun v => uncut "self.value" (dateEncode v) := no1 dateEncode_iff (.obj 1) [] (tell []) longS (by decide +kernel)
theorem binaryStr_uncut : ¬L0 BinaryStrAt (uncut "self.data" binaryStr) := no0 binaryStr_iff [] (tell []) longS (by decide +kernel)
theorem binaryEq_uncut : ¬L1 BinaryEqAt fun v => uncut "self.data" (binaryEq v) := no1 binaryEq_iff (bytesV []) [] (tell []) longS (by decide +kernel)
theorem binaryEncode_uncut : ¬L1 BinaryEncodeAt fun v => uncut "self.data" (binaryEncode v) := no1 binaryEncode_iff (.obj 1) [] (tell []) longS (by decide +kernel)

/-! ### ExpatParser and Marshaller -/
theorem expatFeed_uncut : ¬L1 ExpatFeedAt fun v => uncut "self._parser" (expatFeed v) := no1 expatFeed_iff (st "a") [] (tell []) longS (by decide +kernel)
theorem expatClose_uncut : ¬L0 ExpatCloseAt (uncut "self._target" expatClose) := no0 expatClose_iff [] (tell []) (longS [("self._parser", .obj 1)]) (by decide +kernel)
def fill (l : List (String × V)) : S := longS (l ++ [("out", .nil), ("self.data", .none)])
theorem dumpNil_uncut : ¬L2 (fun _ => DumpNilAt) (fun _ W => uncut "self.allow_none" (dumpNil W)) := no2 (m := fun _ => dumpNil) dumpNil_iff .none outW [] (tell []) (fill []) (by decide +kernel)
theorem dumpArray_uncut : ¬Ln (fun n => DumpArrayAt (DumpAt n) n) (fun n v W => uncut "self.memo" (arrayA n v W)) := noN (m := arrayA) (dumpArray_iff fun _ _ _ => dump_iff) 3 .nil outW [] (tell [ok (.int 7)]) (fill []) (by decide +kernel)
theorem dumpStruct_uncut : ¬StructLaw (fun f n v W => uncut "self.memo" (structA f n v W)) := struct_wrong none 3 (dictV []) outW [] (tell [ok (.int 7)]) (fill []) (by decide +kernel)
/-- The object has no encode, and its `__dict__` is dumped as a struct, for which there is no memo. -/
theorem dumpInstance_uncut : ¬Ln (fun n => DumpInstanceAt (DumpAt n) n) (fun n v W => uncut "self.memo" (instanceA n v W)) :=
  noN (m := instanceA) (dumpInstance_iff fun _ _ _ => dump_iff) 3 (.obj 1) outW [] (tell [ok (.obj 2), ok (dictV []), ok (.int 7)]) (fill []) (by decide +kernel)
theorem dump_uncut : ¬Ln DumpAt (fun n v W => uncut "self.memo" (dumpM n v W)) := noN dump_iff 3 .nil outW [] (tell [ok (.int 7)]) (fill []) (by decide +kernel)
theorem dumps_uncut : ¬DumpsLaw (fun n v => uncut "self.memo" (dumps n v)) := dumps_wrong 4 (Dt.tupleV [.nil]) (tell [ok (.int 7)]) (fill []) (by decide +kernel)

/-! ### Unmarshaller -/
theorem closeU_uncut : ¬L0 CloseAt (uncut "self._type" closeU) := no0 closeU_iff [] (tell []) longS (by decide +kernel)
theorem methodName_uncut : ¬L0 (fun _ => MethodNameAt) (uncut "self._methodname" methodName) := no0 (fun {w _ _} => methodName_iff (w := w)) [] (tell []) longS (by decide +kernel)
theorem startU_uncut : ¬StartLaw (fun t a => uncut "self._marks" (startU t a)) := startU_wrong (cs "array") longS (by decide +kernel)
theorem dataU_uncut : ¬L1 (fun v _ => PushAt "self._data" v) (fun v => uncut "self._data" (dataU v)) := no1 (fun {_ w _ _} => pushA_iff (w := w)) (st "a") [] (tell []) longS (by decide +kernel)
theorem endU_uncut : ¬EndLaw (fun t => uncut "self._data" (endU t)) := endU_wrong (cs "string") longS (by decide +kernel)
theorem endDispatch_uncut : ¬DispatchLaw (fun t v => uncut "self._encoding" (endDispatch t v)) := dispatch_wrong (cs "string") (st "x") longS (by decide +kernel)
theorem endNil_uncut : ¬LD EndNilAt (fun _ => uncut "self.append" endNil) := noD endNil_iff .none (tell []) longS (by decide +kernel)
theorem endBoolean_uncut : ¬L1 EndBooleanAt (fun v => uncut "self.append" (endBoolean v)) := no1 endBoolean_iff (st "1") [] (tell []) longS (by decide +kernel)
theorem endInt_uncut : ¬L1 (EndCallAt "int") (fun v => uncut "self.append" (endCall "int" v)) := no1 (At := EndCallAt "int") (m := endCall "int") endCall_iff (st "1") [] (tell []) longS (by decide +kernel)
theorem endDouble_uncut : ¬L1 (EndCallAt "float") (fun v => uncut "self.append" (endCall "float" v)) := no1 (At := EndCallAt "float") (m := endCall "float") endCall_iff (st "1") [] (tell []) longS (by decide +kernel)
theorem endDecimal_uncut : ¬L1 (EndCallAt "Decimal") (fun v => uncut "self.append" (endCall "Decimal" v)) := no1 (At := EndCallAt "Decimal") (m := endCall "Decimal") endCall_iff (st "1") [] (tell []) longS (by decide +kernel)
theorem endString_uncut : ¬L1 EndStringAt (fun v => uncut "self._encoding" (endString v)) := no1 endString_iff (st "a") [] (tell []) longS (by decide +kernel)
theorem endArray_uncut : ¬LD (fun _ => EndArrayAt) (fun _ => uncut "self._marks" endArray) := noD (fun {w _ _} => endArray_iff (w := w)) .none (tell []) longS (by decide +kernel)
theorem endStruct_uncut : ¬LD EndStructAt (fun _ => uncut "self._marks" endStruct) := noD endStruct_iff .none (tell []) longS (by decide +kernel)
theorem endBase64_uncut : ¬L1 EndBase64At (fun v => uncut "self._use_bytes" (endBase64 v)) := no1 endBase64_iff (st "YQ==") [] b1 longS (by decide +kernel)
theorem endDateTime_uncut : ¬L1 EndDateTimeAt (fun v => uncut "self._use_datetime" (endDateTime v)) := no1 endDateTime_iff (st "a") [] t1 longS (by decide +kernel)
theorem endValue_uncut : ¬L1 EndValueAt (fun v => uncut "self._value" (endValue v)) := no1 endValue_iff (st "a") [] (tell []) longS (by decide +kernel)
theorem endMethodName_uncut : ¬L1 EndMethodNameAt (fun v => uncut "self._encoding" (endMethodName v)) := no1 endMethodName_iff (st "a") [] (tell []) longS (by decide +kernel)

/-! ### GzipDecodedResponse, MultiCallIterator, Transport -/
theorem responseClose_uncut : ¬L0 ResponseCloseAt (uncut "self.io" responseClose) := no0 responseClose_iff [] (tell []) longS (by decide +kernel)
theorem resultAt_uncut : ¬L1 ResultAt (fun v => uncut "self.results" (resultAt v)) := no1 result_iff (.int 0) [] (tell []) longS (by decide +kernel)
theorem getparserT_uncut : ¬L0 GetparserTAt (uncut "self._use_datetime" getparserT) := no0 getparserT_iff [] (tell []) longS (by decide +kernel)
theorem makeConnection_uncut : ¬L1 MakeConnectionAt (fun v => uncut "self._connection" (makeConnection v)) := no1 makeConnection_iff (st "h") [] (tell []) longS (by decide +kernel)
theorem closeT_uncut : ¬L0 CloseTAt (uncut "self._connection" closeT) := no0 closeT_iff [] (tell []) longS (by decide +kernel)
theorem sendRequest_uncut : ¬SendRequestLaw (fun h g b d => uncut "self._headers" (sendRequest h g b d)) :=
  fun L => law_wrong (fun _ _ _ => sendRequest_iff) [] (tell [ok (.obj 1)]) longS (by decide +kernel) (L (st "h") (st "/g") (st "b") .none _ _)
theorem sendContent_uncut : ¬L2 SendContentAt (fun c b => uncut "self.encode_threshold" (sendContent c b)) := no2 sendContent_iff (.obj 1) (bytesV []) [] (tell []) longS (by decide +kernel)
theorem parseResponse_uncut : ¬ParseResponseLaw (fun n r => uncut "self.verbose" (parseResponse n r)) :=
  fun L => law_wrong (fun _ _ _ => parseResponse_iff) [] (tell [no, ok (Dt.tupleV [.obj 2, .obj 3]), ok (bytesV (cs "a"))]) longS (by decide +kernel) (L.1 3 (.obj 1) _ _)
theorem safeConnection_uncut : ¬L1 SafeConnectionAt (fun v => uncut "self._connection" (safeConnection v)) := no1 safeConnection_iff (st "h") [] (tell []) longS (by decide +kernel)

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
