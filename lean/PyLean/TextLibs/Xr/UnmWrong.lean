import PyLean.TextLibs.Xr.Unm
import PyLean.TextLibs.Xr.MarshWrong

/-! The laws of Unmarshaller for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

def initUA (d b : Option V) : M V := initU (d.getD (.bool false)) (b.getD (.bool false))
def InitULaw (p : Option V → Option V → M V) : Prop := ∀ d b d' b', Arg d (.bool false) d' → Arg b (.bool false) b' → ∀ w s, InitUAt d' b' w s (p d b w s)
def SetLaw (n : String) (v : V → V) (p : V → V → M V) : Prop := ∀ a b w s, p a b w s = (.ok .none, s.put [(cs n, v a)])
/-- `xml(encoding, standalone)`: standalone is not looked at. -/
def xmlU (encoding _standalone : V) : M V := putA "self._encoding" encoding
/-- `start(tag, attrs)`: the attributes are not looked at. -/
def StartLaw (p : T → V → M V) : Prop := ∀ tag attrs w s, StartAt tag w s (p tag attrs w s)
def DispatchLaw (p : T → V → M V) : Prop := ∀ tag data w s, EndDispatchAt tag data w s (p tag data w s)
def EndLaw (p : T → M V) : Prop := ∀ tag w s, EndAt tag w s (p tag w s)
/-- A handler that does not look at its text -/
def LD (At : World → S → R V → Prop) (p : V → M V) : Prop := ∀ data w s, At w s (p data w s)
def UnmHere : Prop := InitULaw initUA ∧ L0 CloseAt closeU ∧ L0 (fun _ => MethodNameAt) methodName ∧ SetLaw "self._encoding" id xmlU ∧ StartLaw startU ∧ L1 (fun v _ => PushAt "self._data" v) dataU ∧ EndLaw endU ∧ DispatchLaw endDispatch
def EndsHere : Prop := LD EndNilAt (fun _ => endNil) ∧ L1 EndBooleanAt endBoolean ∧ L1 (EndCallAt "int") (endCall "int") ∧ L1 (EndCallAt "float") (endCall "float") ∧ L1 (EndCallAt "Decimal") (endCall "Decimal") ∧ L1 EndStringAt endString ∧ LD (fun _ => EndArrayAt) (fun _ => endArray) ∧
  LD EndStructAt (fun _ => endStruct) ∧ L1 EndBase64At endBase64 ∧ L1 EndDateTimeAt endDateTime ∧ L1 EndValueAt endValue ∧ (∀ data w s, endBy data .params w s = (.ok .none, s.put [(cs "self._type", st "params")])) ∧
  (∀ data w s, endBy data .fault w s = (.ok .none, s.put [(cs "self._type", st "fault")])) ∧ L1 EndMethodNameAt endMethodName
theorem initU_here : InitULaw initUA := fun _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact initU_iff.2 rfl
theorem unmHere : UnmHere := ⟨initU_here, fun _ _ => closeU_iff.2 rfl, fun w _ => (methodName_iff (w := w)).2 rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => startU_iff.2 rfl, fun _ w _ => (pushA_iff (w := w)).2 rfl, fun _ _ _ => endU_iff.2 rfl, fun _ _ _ _ => endDispatch_iff.2 rfl⟩
theorem endsHere : EndsHere := ⟨fun _ _ _ => endNil_iff.2 rfl, fun _ _ _ => endBoolean_iff.2 rfl, fun _ _ _ => endCall_iff.2 rfl, fun _ _ _ => endCall_iff.2 rfl, fun _ _ _ => endCall_iff.2 rfl, fun _ _ _ => endString_iff.2 rfl, fun _ w _ => (endArray_iff (w := w)).2 rfl,
  fun _ _ _ => endStruct_iff.2 rfl, fun _ _ _ => endBase64_iff.2 rfl, fun _ _ _ => endDateTime_iff.2 rfl, fun _ _ _ => endValue_iff.2 rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => endMethodName_iff.2 rfl⟩

def uS (l : List (String × V) := []) : S := have_ (l ++ [("self._type", .none), ("self._stack", .nil), ("self._marks", .nil), ("self._data", .nil), ("self._value", .bool true), ("self._methodname", .none), ("self._encoding", .none), ("self.append", stackAppend), ("self._use_datetime", .bool false), ("self._use_bytes", .bool false)])
def us : List String := ["self._type", "self._stack", "self._marks", "self._data", "self._value", "self._methodname", "self._encoding", "self._use_datetime", "self._use_bytes"]

/-! ### __init__, close, getmethodname, xml -/
theorem initU_wrong {p : Option V → Option V → M V} (d b : Option V) (h : look us (p d b (tell []) (have_ [])) ≠ look us (initUA d b (tell []) (have_ []))) : ¬InitULaw p := fun L => law_wrong (fun _ _ _ => initU_iff) _ _ _ h (L d b _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- use_builtin_types counts for bytes only. -/
theorem initU_wrong1 : ¬InitULaw (fun d b => do let _ ← initUA d b; let _ ← putA "self._use_datetime" (d.getD (.bool false)); return .none) := initU_wrong none (some (.bool true)) (by decide +kernel)
theorem initU_wrong2 : ¬InitULaw (fun d b => do let _ ← initUA d b; let _ ← putA "self._encoding" .none; return .none) := initU_wrong none none (by decide +kernel)
/-- use_datetime gives builtin bytes too. -/
theorem initU_wrong3 : ¬InitULaw (fun d b => initUA d (if b.isSome = true then b else d)) := initU_wrong (some (.bool true)) none (by decide +kernel)
theorem initU_wrong4 : ¬InitULaw (fun d b => initUA (some (d.getD (.bool true))) b) := initU_wrong none none (by decide +kernel)
/-- An open array is no error. -/
theorem closeU_wrong1 : ¬L0 CloseAt (do if (← ua "self._type") = .none then raise (responseX []) else closeEnd) := no0 closeU_iff [] (tell []) (uS [("self._type", st "params"), ("self._marks", V.list [.int 0])]) (by decide +kernel)
/-- A fault is given back as a value. -/
theorem closeU_wrong2 : ¬L0 CloseAt (do if (← ua "self._type") = .none then raise (responseX []) else ifV (← ua "self._marks") (raise (responseX [])) (do return Dt.tupleV (← listA "self._stack"))) :=
  no0 closeU_iff [] (tell []) (uS [("self._type", st "fault"), ("self._stack", V.list [dictV [(st "faultCode", .int 1), (st "faultString", st "m")]])]) (by decide +kernel)
theorem closeU_wrong3 : ¬L0 CloseAt (do if (← ua "self._type") = .none then return Dt.tupleV [] else closeU) := no0 closeU_iff [] (tell []) (uS) (by decide +kernel)
/-- The stack itself, a list -/
theorem closeU_wrong4 : ¬L0 CloseAt (do let r ← closeU; match tupleOf r with | some l => return V.list l | none => return r) := no0 closeU_iff [] (tell []) (uS [("self._type", st "params"), ("self._stack", V.list [.int 1])]) (by decide +kernel)
/-- A key of a subclass of str is no name of a parameter. -/
theorem closeU_wrong5 : ¬L0 CloseAt (unseen "text of " closeU) := no0 closeU_iff [] (tell []) (uS [("text of 5", st "faultCode"), ("self._type", st "fault"), ("self._stack", V.list [dictV [(.obj 5, .int 1), (st "faultString", st "m")]])]) (by decide +kernel)
theorem methodName_wrong1 : ¬L0 (fun _ => MethodNameAt) (ua "self._type") := no0 (fun {w _ _} => methodName_iff (w := w)) [] (tell []) (uS [("self._methodname", st "m")]) (by decide +kernel)
theorem methodName_wrong2 : ¬L0 (fun _ => MethodNameAt) (do ifV (← ua "self._methodname") (ua "self._methodname") (return st "")) := no0 (fun {w _ _} => methodName_iff (w := w)) [] (tell []) (uS) (by decide +kernel)
theorem methodName_wrong3 : ¬L0 (fun _ => MethodNameAt) (do return .str (← strM (← ua "self._methodname"))) := no0 (fun {w _ _} => methodName_iff (w := w)) [] (tell []) (uS) (by decide +kernel)
theorem set_wrong {n p} {v : V → V} (a b : V) (ns) (d : look ns (p a b (tell []) uS) ≠ look ns ((.ok V.none, uS.put [(cs n, v a)]) : R V)) : ¬SetLaw n v p := fun L => off ns (L _ _ _ _) d
theorem xmlU_wrong1 : ¬SetLaw "self._encoding" id (fun _ b => putA "self._encoding" b) := set_wrong (st "a") .none ["self._encoding"] (by decide +kernel)
theorem xmlU_wrong2 : ¬SetLaw "self._encoding" id (fun a _ => if a = .none then putA "self._encoding" (st "utf-8") else putA "self._encoding" a) := set_wrong .none .none ["self._encoding"] (by decide +kernel)
theorem xmlU_wrong3 : ¬SetLaw "self._encoding" id (fun a _ => do let _ ← putA "self._encoding" a; return a) := set_wrong (st "a") .none ["self._encoding"] (by decide +kernel)

/-! ### start, data, end, end_dispatch -/
theorem startU_wrong {p : T → V → M V} (tag : T) (s) (d : look us (p tag .none (tell []) s) ≠ look us (startU tag .none (tell []) s)) : ¬StartLaw p := fun L => law_wrong (fun _ _ _ => startU_iff (a := .none)) us _ _ d (L tag .none _ _)
/-- The first part of the tag -/
theorem startU_wrong1 : ¬StartLaw (fun t a => startU (t.takeWhile (· ≠ 58)) a) := startU_wrong (cs "value:int") uS (by decide +kernel)
/-- Only an array has a mark. -/
theorem startU_wrong2 : ¬StartLaw (fun t _ => if lastPart t = cs "array" then do let _ ← mark; startEnd (lastPart t) else startEnd (lastPart t)) := startU_wrong (cs "struct") uS (by decide +kernel)
/-- An unknown tag is an error outside of a value too. -/
theorem startU_wrong3 : ¬StartLaw (fun t a => do if (tagOf (lastPart t)).isNone = true then raise (responseX (UnicodeObj.unicodeRepr (cs "unknown tag " ++ UnicodeObj.unicodeRepr (lastPart t)))) else startU t a) := startU_wrong (cs "param") (uS [("self._value", .bool false)]) (by decide +kernel)
/-- The text before a tag stays. -/
theorem startU_wrong4 : ¬StartLaw (fun t a => do let d ← ua "self._data"; let _ ← startU t a; putA "self._data" d) := startU_wrong (cs "value") (uS [("self._data", V.list [st "a"])]) (by decide +kernel)
theorem dataU_wrong1 : ¬L1 (fun v _ => PushAt "self._data" v) (fun v => putA "self._data" (V.list [v])) := no1 (fun {_ w _ _} => pushA_iff (w := w)) (st "a") us (tell []) (uS [("self._data", V.list [st "b"])]) (by decide +kernel)
theorem dataU_wrong2 : ¬L1 (fun v _ => PushAt "self._data" v) (fun v => do putA "self._data" (V.list (v :: (← listA "self._data")))) := no1 (fun {_ w _ _} => pushA_iff (w := w)) (st "a") us (tell []) (uS [("self._data", V.list [st "b"])]) (by decide +kernel)
/-- White space is left out. -/
theorem dataU_wrong3 : ¬L1 (fun v _ => PushAt "self._data" v) (fun v => if v = st " " then return .none else dataU v) := no1 (fun {_ w _ _} => pushA_iff (w := w)) (st " ") us (tell []) uS (by decide +kernel)
theorem endU_wrong {p : T → M V} (tag : T) (s) (d : look us (p tag (tell []) s) ≠ look us (endU tag (tell []) s)) : ¬EndLaw p := fun L => law_wrong (fun _ _ _ => endU_iff) us _ _ d (L tag _ _)
def dS : S := uS [("self._data", V.list [st "a", st "b"])]
/-- Only the last piece of the text -/
theorem endU_wrong1 : ¬EndLaw (fun t => match handler t with | none => return .none | some m => do endBy ((← listA "self._data").getLastD (st "")) m) := endU_wrong (cs "string") dS (by decide +kernel)
/-- A tag with a prefix is unknown. -/
theorem endU_wrong2 : ¬EndLaw (fun t => match tagOf t with | none => return .none | some m => do endBy (← joinM (← listA "self._data")) m) := endU_wrong (cs "ex:string") dS (by decide +kernel)
theorem endU_wrong3 : ¬EndLaw (fun t => match handler t with | none => raise (responseX []) | some _ => endU t) := endU_wrong (cs "param") dS (by decide +kernel)
/-- The text is joined for an unknown tag too. -/
theorem endU_wrong4 : ¬EndLaw (fun t => do let d ← joinM (← listA "self._data"); endDispatch t d) := endU_wrong (cs "param") (uS [("self._data", V.list [.int 1])]) (by decide +kernel)
theorem dispatch_wrong {p : T → V → M V} (tag : T) (v : V) (s) (d : look us (p tag v (tell []) s) ≠ look us (endDispatch tag v (tell []) s)) : ¬DispatchLaw p := fun L => law_wrong (fun _ _ _ => endDispatch_iff) us _ _ d (L tag v _ _)
theorem endDispatch_wrong1 : ¬DispatchLaw (fun t _ => endU t) := dispatch_wrong (cs "string") (st "x") dS (by decide +kernel)
theorem endDispatch_wrong2 : ¬DispatchLaw (fun t v => match tagOf t with | none => return .none | some m => endBy v m) := dispatch_wrong (cs "ex:string") (st "x") dS (by decide +kernel)
theorem endDispatch_wrong3 : ¬DispatchLaw (fun t v => match handler t with | none => raise (responseX []) | some m => endBy v m) := dispatch_wrong (cs "param") (st "x") dS (by decide +kernel)

/-! ### The handlers -/
theorem noD {At : World → S → R V → Prop} {p : V → M V} {m : M V} (h : ∀ {w s y}, At w s y ↔ y = m w s) (v w s) (d : look us (p v w s) ≠ look us (m w s)) : ¬LD At p := fun L => law_wrong (fun _ _ _ => h) us w s d (L v w s)
theorem endNil_wrong1 : ¬LD EndNilAt (fun _ => one (return st "")) := noD endNil_iff .none (tell []) uS (by decide +kernel)
/-- _value stays. -/
theorem endNil_wrong2 : ¬LD EndNilAt (fun _ => pushV (return .none)) := noD endNil_iff .none (tell []) uS (by decide +kernel)
/-- None is put on the stack only for an empty element. -/
theorem endNil_wrong3 : ¬LD EndNilAt (fun v => if v = st "" then endNil else return .none) := noD endNil_iff (st "a") (tell []) uS (by decide +kernel)
theorem endBoolean_wrong1 : ¬L1 EndBooleanAt (fun v => one (return .bool (decide (v = st "1")))) := no1 endBoolean_iff (st "x") us (tell []) uS (by decide +kernel)
/-- "true" counts too. -/
theorem endBoolean_wrong2 : ¬L1 EndBooleanAt (fun v => if v = st "true" then one (return .bool true) else endBoolean v) := no1 endBoolean_iff (st "true") us (tell []) uS (by decide +kernel)
theorem endBoolean_wrong3 : ¬L1 EndBooleanAt (fun v => if v = st "0" then one (return .bool true) else endBoolean v) := no1 endBoolean_iff (st "0") us (tell []) uS (by decide +kernel)
theorem call_wrong1 (n) (d : look us (pushV (call n [st "1"]) (tell [ok (.int 1)]) uS) ≠ look us (endCall n (st "1") (tell [ok (.int 1)]) uS)) : ¬L1 (EndCallAt n) (fun v => pushV (call n [v])) := no1 (At := EndCallAt n) (m := endCall n) endCall_iff (st "1") us (tell [ok (.int 1)]) uS d
theorem endInt_wrong1 : ¬L1 (EndCallAt "int") (fun v => pushV (call "int" [v])) := call_wrong1 _ (by decide +kernel)
/-- An empty text is 0. -/
theorem endInt_wrong2 : ¬L1 (EndCallAt "int") (fun v => if v = st "" then one (return .int 0) else endCall "int" v) := no1 (At := EndCallAt "int") (m := endCall "int") endCall_iff (st "") us (tell [err]) uS (by decide +kernel)
theorem endInt_wrong3 : ¬L1 (EndCallAt "int") (endCall "float") := no1 (At := EndCallAt "int") (m := endCall "int") endCall_iff (st "1") us (tell []) uS (by decide +kernel)
theorem endDouble_wrong1 : ¬L1 (EndCallAt "float") (fun v => pushV (call "float" [v])) := call_wrong1 _ (by decide +kernel)
theorem endDouble_wrong2 : ¬L1 (EndCallAt "float") (endCall "Decimal") := no1 (At := EndCallAt "float") (m := endCall "float") endCall_iff (st "1") us (tell []) uS (by decide +kernel)
/-- What is no number is put on the stack as a text. -/
theorem endDouble_wrong3 : ¬L1 (EndCallAt "float") (fun v => one (tryX (call "float" [v]) ["ValueError"] fun _ => return v)) := no1 (At := EndCallAt "float") (m := endCall "float") endCall_iff (st "x") us (tell [err]) uS (by decide +kernel)
theorem endBigdecimal_wrong1 : ¬L1 (EndCallAt "Decimal") (fun v => pushV (call "Decimal" [v])) := call_wrong1 _ (by decide +kernel)
theorem endBigdecimal_wrong2 : ¬L1 (EndCallAt "Decimal") (endCall "float") := no1 (At := EndCallAt "Decimal") (m := endCall "Decimal") endCall_iff (st "1") us (tell []) uS (by decide +kernel)
theorem endBigdecimal_wrong3 : ¬L1 (EndCallAt "Decimal") (fun v => one (do call "Decimal" [← call "float" [v]])) := no1 (At := EndCallAt "Decimal") (m := endCall "Decimal") endCall_iff (st "1") us (tell []) uS (by decide +kernel)
/-- The text is decoded without looking at _encoding. -/
theorem endString_wrong1 : ¬L1 EndStringAt (fun v => one (method "decode" v [st "utf-8"])) := no1 endString_iff (st "a") us (tell []) uS (by decide +kernel)
theorem endString_wrong2 : ¬L1 EndStringAt (fun v => one (return v)) := no1 endString_iff (.obj 1) us (tell []) (uS [("self._encoding", st "latin-1")]) (by decide +kernel)
theorem endString_wrong3 : ¬L1 EndStringAt (fun v => one (match v with | .str t => return .str (Bd.strip t) | v => return v)) := no1 endString_iff (st " a") us (tell []) uS (by decide +kernel)
def aS : S := uS [("self._stack", V.list [.int 1, .int 2, .int 3]), ("self._marks", V.list [.int 0, .int 1])]
theorem endArray_wrong1 : ¬LD (fun _ => EndArrayAt) (fun _ => folded fun l => return Dt.tupleV l) := noD (fun {w _ _} => endArray_iff (w := w)) .none (tell []) aS (by decide +kernel)
/-- The whole stack is taken. -/
theorem endArray_wrong2 : ¬LD (fun _ => EndArrayAt) (fun _ => do let l ← listA "self._stack"; let _ ← endArray; putA "self._stack" (V.list [V.list l])) := noD (fun {w _ _} => endArray_iff (w := w)) .none (tell []) aS (by decide +kernel)
/-- The first mark and not the last -/
theorem endArray_wrong3 : ¬LD (fun _ => EndArrayAt) (fun _ => do putA "self._marks" (V.list (← listA "self._marks").reverse) >>= fun _ => endArray) := noD (fun {w _ _} => endArray_iff (w := w)) .none (tell []) aS (by decide +kernel)
/-- Without a mark the whole stack is the array. -/
theorem endArray_wrong4 : ¬LD (fun _ => EndArrayAt) (fun _ => do if (← listA "self._marks") = [] then putA "self._stack" (V.list [V.list (← listA "self._stack")]) else endArray) := noD (fun {w _ _} => endArray_iff (w := w)) .none (tell []) uS (by decide +kernel)
def cS (l : List V) : S := uS [("self._stack", V.list l), ("self._marks", V.list [.int 0])]
/-- A key without a value is left out. -/
theorem endStruct_wrong1 : ¬LD EndStructAt (fun _ => folded fun l => pairUp (if l.length % 2 = 1 then l.dropLast else l) []) := noD endStruct_iff .none (tell []) (cS [st "a", .int 1, st "b"]) (by decide +kernel)
/-- The first value of a key stays. -/
theorem endStruct_wrong2 : ¬LD EndStructAt (fun _ => folded fun l => match l with | [k, v, k', _] => if k = k' then return dictV [(k, v)] else pairUp l [] | l => pairUp l []) := noD endStruct_iff .none (tell []) (cS [st "a", .int 1, st "a", .int 2]) (by decide +kernel)
/-- Value and key are changed over. -/
theorem endStruct_wrong3 : ¬LD EndStructAt (fun _ => folded fun l => match l with | [a, b] => pairUp [b, a] [] | l => pairUp l []) := noD endStruct_iff .none (tell []) (cS [st "a", st "b"]) (by decide +kernel)
/-- A list as a key is no error. -/
theorem endStruct_wrong4 : ¬LD EndStructAt (fun _ => folded fun l => match l with | [k, v] => return dictV [(k, v)] | l => pairUp l []) := noD endStruct_iff .none (tell []) (cS [.nil, st "b"]) (by decide +kernel)
/-- A key of a subclass of str is another key than its text. -/
theorem endStruct_wrong5 : ¬LD EndStructAt (fun _ => unseen "text of " endStruct) := noD endStruct_iff .none (tell [ok (.int 7)]) (uS [("text of 5", st "a"), ("self._stack", V.list [st "a", .int 1, .obj 5, .int 2]), ("self._marks", V.list [.int 0])]) (by decide +kernel)
/-- The TypeError of a hash goes on with its own text. -/
theorem endStruct_wrong6 : ¬LD EndStructAt (fun _ => folded fun l => match l with | [k, v] => (do let _ ← call "hash" [k]; return dictV [(k, v)]) | l => pairUp l []) := noD endStruct_iff .none (tell [.error (typeX (cs "no")), ok (st "C")]) (cS [.obj 5, .int 1]) (by decide +kernel)
def b1 : World := tell [ok (bytesV (cs "a"))]
theorem endBase64_wrong1 : ¬L1 EndBase64At (fun v => do let d ← call "base64.decodebytes" [← encodeA v]; one (return made "Binary" d)) := no1 endBase64_iff (st "YQ==") us b1 (uS [("self._use_bytes", .bool true)]) (by decide +kernel)
theorem endBase64_wrong2 : ¬L1 EndBase64At (fun v => do let d ← call "base64.decodebytes" [← encodeA v]; one (return d)) := no1 endBase64_iff (st "YQ==") us b1 uS (by decide +kernel)
/-- The text is given as it is, without encode. -/
theorem endBase64_wrong3 : ¬L1 EndBase64At (fun v => do let d ← call "base64.decodebytes" [v]; ifV (← ua "self._use_bytes") (one (return d)) (one (return made "Binary" d))) := no1 endBase64_iff (st "YQ==") us b1 uS (by decide +kernel)
def t1 : World := tell [ok (.int 7), ok six, ok (.obj 5)]
theorem endDateTime_wrong1 : ¬L1 EndDateTimeAt (fun v => do let _ ← makeDate v; let _ ← pushV (dateType v); return .none) := no1 endDateTime_iff (st "a") us t1 uS (by decide +kernel)
theorem endDateTime_wrong2 : ¬L1 EndDateTimeAt (fun v => do let d ← makeDate v; let _ ← pushV (return d); return .none) := no1 endDateTime_iff (st "a") us t1 (uS [("self._use_datetime", .bool true)]) (by decide +kernel)
/-- _value is 0 after it, as after the others. -/
theorem endDateTime_wrong3 : ¬L1 EndDateTimeAt (fun v => do let _ ← endDateTime v; noValue) := no1 endDateTime_iff (st "a") us t1 uS (by decide +kernel)
/-- The text is put on the stack also when an element was inside. -/
theorem endValue_wrong1 : ¬L1 EndValueAt endString := no1 endValue_iff (st "a") us (tell []) (uS [("self._value", .int 0)]) (by decide +kernel)
theorem endValue_wrong2 : ¬L1 EndValueAt (fun _ => return .none) := no1 endValue_iff (st "a") us (tell []) uS (by decide +kernel)
/-- The end_string of a subclass is not asked. -/
theorem endValue_wrong4 : ¬L1 EndValueAt (fun v => unseen "own " (endValue v)) := no1 endValue_iff (st "a") us (tell []) (uS [("own self.end_string", .bool true)]) (by decide +kernel)
/-- What the end_string of a subclass answers is given. -/
theorem endValue_wrong5 : ¬L1 EndValueAt (fun v => do ifV (← ua "self._value") (through "self.end_string" [v] (endString v)) (return .none)) := no1 endValue_iff (st "a") us (tell [.ok (.int 1)]) (uS [("own self.end_string", .bool true)]) (by decide +kernel)
/-- An empty value is no value. -/
theorem endValue_wrong3 : ¬L1 EndValueAt (fun v => if v = st "" then return .none else endValue v) := no1 endValue_iff (st "") us (tell []) uS (by decide +kernel)
def TypeLaw (n : String) (p : V → M V) : Prop := ∀ data w s, p data w s = (.ok .none, s.put [(cs "self._type", st n)])
theorem type_wrong {n p} (s) (d : look us (p (st "a") (tell []) s) ≠ look us ((.ok V.none, s.put [(cs "self._type", st n)]) : R V)) : ¬TypeLaw n p := fun L => off us (L _ _ _) d
theorem endParams_wrong1 : ¬TypeLaw "params" (fun d => endBy d .fault) := type_wrong uS (by decide +kernel)
theorem endParams_wrong2 : ¬TypeLaw "params" (fun d => do let _ ← endBy d .params; noValue) := type_wrong uS (by decide +kernel)
/-- A type that is there stays. -/
theorem endParams_wrong3 : ¬TypeLaw "params" (fun d => do if (← ua "self._type") = .none then endBy d .params else return .none) := type_wrong (uS [("self._type", st "methodName")]) (by decide +kernel)
theorem endFault_wrong1 : ¬TypeLaw "fault" (fun d => endBy d .params) := type_wrong uS (by decide +kernel)
theorem endFault_wrong2 : ¬TypeLaw "fault" (fun d => do let _ ← endBy d .fault; noValue) := type_wrong uS (by decide +kernel)
theorem endFault_wrong3 : ¬TypeLaw "fault" (fun d => do if (← ua "self._type") = .none then endBy d .fault else return .none) := type_wrong (uS [("self._type", st "params")]) (by decide +kernel)
/-- The type stays. -/
theorem endMethodName_wrong1 : ¬L1 EndMethodNameAt (fun v => do let d ← decoded v; putA "self._methodname" d) := no1 endMethodName_iff (st "a") us (tell []) uS (by decide +kernel)
/-- The name goes on the stack. -/
theorem endMethodName_wrong2 : ¬L1 EndMethodNameAt (fun v => do let _ ← endString v; putA "self._type" (st "methodName")) := no1 endMethodName_iff (st "a") us (tell []) uS (by decide +kernel)
theorem endMethodName_wrong3 : ¬L1 EndMethodNameAt (fun v => do let _ ← putA "self._methodname" v; putA "self._type" (st "methodName")) := no1 endMethodName_iff (.obj 1) us (tell []) (uS [("self._encoding", st "latin-1")]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
