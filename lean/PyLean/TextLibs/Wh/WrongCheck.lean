import PyLean.TextLibs.Wh.WrongSimple
import PyLean.TextLibs.Wh.Check

/-! Lib/wsgiref/validate.py:295-438: the laws of Wh/Check.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The attributes l are there, or each attribute is; repr() gives r. -/
def atW (gone : List String := []) (r : A := txt "r") : World := slW (gone.map fun n => (n, oops "AttributeError")) [("repr", [r])]
def CheckInputL (p : V → M V) : Prop := Obeys CheckInputAt p
/-- __iter__ is not asked for. -/
theorem checkInput_wrong1 : ¬CheckInputL (needsAll "wsgi.input" · ["read", "readline", "readlines"]) := wr checkInput_iff me1 (atW ["__iter__"]) (by decide +kernel)
/-- The other name in the message -/
theorem checkInput_wrong2 : ¬CheckInputL (needsAll "wsgi.errors" · ["read", "readline", "readlines", "__iter__"]) := wr checkInput_iff me1 (atW ["read"]) (by decide +kernel)
/-- repr() is called only for the error. -/
theorem checkInput_wrong3 : ¬CheckInputL (fun v => faked (isFn "repr") (txt "r") (checkInput v)) := wr checkInput_iff me1 (atW [] ose) (by decide +kernel)
/-- Nothing is raised. -/
theorem checkInput_wrong4 : ¬CheckInputL (fun v => passes "AssertionError" (checkInput v)) := wr checkInput_iff .none (atW) (by decide +kernel)
def CheckErrorsL (p : V → M V) : Prop := Obeys CheckErrorsAt p
/-- writelines is not asked for. -/
theorem checkErrors_wrong1 : ¬CheckErrorsL (needsAll "wsgi.errors" · ["flush", "write"]) := wr checkErrors_iff me1 (atW ["writelines"]) (by decide +kernel)
/-- Another order: the message names write first. -/
theorem checkErrors_wrong2 : ¬CheckErrorsL (needsAll "wsgi.errors" · ["write", "flush", "writelines"]) := wr checkErrors_iff me1 (atW ["write", "flush"]) (by decide +kernel)
/-- repr() is called only for the error. -/
theorem checkErrors_wrong3 : ¬CheckErrorsL (fun v => faked (isFn "repr") (txt "r") (checkErrors v)) := wr checkErrors_iff me1 (atW [] ose) (by decide +kernel)
/-- Nothing is raised. -/
theorem checkErrors_wrong4 : ¬CheckErrorsL (fun v => passes "AssertionError" (checkErrors v)) := wr checkErrors_iff .none (atW) (by decide +kernel)

/-! ### check_status -/
def CheckStatusL (p : V → M V) : Prop := Obeys CheckStatusAt p
def csW (n : A := int 200) : World := slW [] [("int", [n])]
/-- A code under 100 is let through. -/
theorem checkStatus_wrong1 : ¬CheckStatusL (fun v => faked (isFn "int") (int 200) (checkStatus v)) := wr checkStatus_iff (st "099 x") (csW (int 99)) (by decide +kernel)
/-- 100 is refused. -/
theorem checkStatus_wrong2 : ¬CheckStatusL (fun v => do let r ← checkStatus v; if (← intM (cs "100")) = 100 then raise (assertT "Status code is invalid: 100") else return r) := wr checkStatus_iff (st "100 x") (csW (int 100)) (by decide +kernel)
/-- No warning for a status of the code alone -/
theorem checkStatus_wrong3 : ¬CheckStatusL (fun v => without "warnings.warn" (checkStatus v)) := wr checkStatus_iff (st "200") csW (by decide +kernel)
/-- A stacklevel is given. -/
theorem checkStatus_wrong4 : ¬CheckStatusL (fun v => altered (renamed "warnings.warn" fun c => { c with kw := [(cs "stacklevel", .int 2)] }) (checkStatus v)) := wr checkStatus_iff (st "200") csW (by decide +kernel)
/-- The length of the code is not looked at. -/
theorem checkStatus_wrong5 : ¬CheckStatusL (fun v => passes "AssertionError" (checkStatus v)) := wr checkStatus_iff (st "2000 x") csW (by decide +kernel)
/-- An empty status is let through. -/
theorem checkStatus_wrong6 : ¬CheckStatusL (fun v => passes "IndexError" (checkStatus v)) := wr checkStatus_iff (st "") csW (by decide +kernel)
/-- The ValueError of int() is lost. -/
theorem checkStatus_wrong7 : ¬CheckStatusL (fun v => passes "ValueError" (checkStatus v)) := wr checkStatus_iff (st "abc x") (csW (oops "ValueError")) (by decide +kernel)
/-- The warning is an error. -/
theorem checkStatus_wrong8 : ¬CheckStatusL (fun v => do let r ← checkStatus v; match v with | .str t => if t.length < 4 then raise (assertT "The status string is short") else return r | _ => return r) := wr checkStatus_iff (st "200") csW (by decide +kernel)

/-! ### check_headers -/
def CheckHeadersL (p : Kinds × V → M V) : Prop := Obeys CheckHeadersAt p
def hs (l : List (String × String)) : V := listV (l.map fun x => V.list [st x.1, st x.2])
def chW : World := slW [] [("repr", [txt "r"])]
/-- The text of the errors is another one, for each check. -/
def chT (m : M V) : M V := retold (fun _ => cs "bad") m
/-- No error comes out. -/
theorem checkHeaders_wrong1 : ¬CheckHeadersL (fun a => passes "AssertionError" (checkHeaders a)) := wr checkHeaders_iff (k0, hs [("Status", "200")]) chW (by decide +kernel)
/-- A tuple of headers is let through. -/
theorem checkHeaders_wrong2 : ¬CheckHeadersL (fun a => if isTuple a.2 = true then return .none else checkHeaders a) := wr checkHeaders_iff (k0, V.list []) chW (by decide +kernel)
/-- Only the first header is looked at. -/
theorem checkHeaders_wrong3 : ¬CheckHeadersL (fun a => checkHeaders (a.1, listV (((listIn a.2).getD []).take 1))) := wr checkHeaders_iff (k0, hs [("a", "b"), ("a:", "b")]) chW (by decide +kernel)
/-- 'Status' is refused only when it is written in lower case. -/
theorem checkHeaders_wrong4 : ¬CheckHeadersL (fun a => if a.2 = hs [("Status", "x")] then return .none else checkHeaders a) := wr checkHeaders_iff (k0, hs [("Status", "x")]) chW (by decide +kernel)
/-- A ':' in a name, a '-' at its end, a digit at its beginning, a control character in a value: each check is left out. -/
def without' (l : V) (a : Kinds × V) : M V := if a.2 = l then return .none else checkHeaders a
theorem checkHeaders_wrong5 : ¬CheckHeadersL (without' (hs [("a:b", "x")])) ∧ ¬CheckHeadersL (without' (hs [("a-", "x")])) ∧ ¬CheckHeadersL (without' (hs [("a_", "x")])) ∧ ¬CheckHeadersL (without' (hs [("9a", "x")])) ∧ ¬CheckHeadersL (without' (hs [("a", "\t")])) :=
  ⟨wr checkHeaders_iff (k0, hs [("a:b", "x")]) chW (by decide +kernel), wr checkHeaders_iff (k0, hs [("a-", "x")]) chW (by decide +kernel), wr checkHeaders_iff (k0, hs [("a_", "x")]) chW (by decide +kernel), wr checkHeaders_iff (k0, hs [("9a", "x")]) chW (by decide +kernel), wr checkHeaders_iff (k0, hs [("a", "\t")]) chW (by decide +kernel)⟩
/-- The texts are others: of the five checks above, of a header that is no tuple and of headers that are no list. -/
theorem checkHeaders_wrong6 : ¬CheckHeadersL (fun a => if a.2 = hs [("a:b", "x")] then chT (checkHeaders a) else checkHeaders a) ∧ ¬CheckHeadersL (fun a => if a.2 = hs [("a-", "x")] then chT (checkHeaders a) else checkHeaders a) ∧ ¬CheckHeadersL (fun a => if a.2 = hs [("9a", "x")] then chT (checkHeaders a) else checkHeaders a) ∧
    ¬CheckHeadersL (fun a => if a.2 = hs [("a", "\t")] then chT (checkHeaders a) else checkHeaders a) ∧ ¬CheckHeadersL (fun a => if a.2 = listV [st "ab"] then chT (checkHeaders a) else checkHeaders a) ∧ ¬CheckHeadersL (fun a => if a.2 = .none then chT (checkHeaders a) else checkHeaders a) :=
  ⟨wr checkHeaders_iff (k0, hs [("a:b", "x")]) chW (by decide +kernel), wr checkHeaders_iff (k0, hs [("a-", "x")]) chW (by decide +kernel), wr checkHeaders_iff (k0, hs [("9a", "x")]) chW (by decide +kernel), wr checkHeaders_iff (k0, hs [("a", "\t")]) chW (by decide +kernel), wr checkHeaders_iff (k0, listV [st "ab"]) chW (by decide +kernel), wr checkHeaders_iff (k0, .none) chW (by decide +kernel)⟩
/-- repr() of the headers is called only for the error. -/
theorem checkHeaders_wrong7 : ¬CheckHeadersL (fun a => faked (isFn "repr") (txt "r") (checkHeaders a)) := wr checkHeaders_iff (k0, .obj 5) (slW [] [("repr", [ose])]) (by decide +kernel)
/-- A header of three members has a message. -/
theorem checkHeaders_wrong8 : ¬CheckHeadersL (fun a => chT (checkHeaders a)) := wr checkHeaders_iff (k0, listV [V.list [st "a", st "b", st "c"]]) chW (by decide +kernel)

/-! ### check_content_type, check_exc_info, check_iterator -/
def CheckTypeL (p : Kinds × V × V → M V) : Prop := Obeys CheckTypeAt p
/-- 204 may have a Content-Type. -/
theorem checkType_wrong1 : ¬CheckTypeL (fun a => passes "AssertionError" (checkType a)) := wr checkType_iff (k0, st "204 x", hs [("Content-Type", "a")]) (csW (int 204)) (by decide +kernel)
/-- 304 needs one. -/
theorem checkType_wrong2 : ¬CheckTypeL (fun a => faked (isFn "int") (int 200) (checkType a)) := wr checkType_iff (k0, st "304 x", hs []) (csW (int 304)) (by decide +kernel)
/-- No Content-Type is no error for 200. -/
theorem checkType_wrong3 : ¬CheckTypeL (fun a => faked (isFn "int") (int 204) (checkType a)) := wr checkType_iff (k0, st "200 x", hs []) csW (by decide +kernel)
/-- Only 'Content-Type' in this writing is found. -/
theorem checkType_wrong4 : ¬CheckTypeL (fun a => if a.2.2 = hs [("content-type", "a")] then raise (assertT "No Content-Type header found in headers ([('content-type', 'a')])") else checkType a) := wr checkType_iff (k0, st "200 x", hs [("content-type", "a")]) csW (by decide +kernel)
/-- The headers are written in the message as one value also when they are a tuple. -/
theorem checkType_wrong5 : ¬CheckTypeL (fun a => if a.2.2 = V.list [] then raise (assertT "No Content-Type header found in headers (())") else checkType a) := wr checkType_iff (k0, st "200 x", V.list []) csW (by decide +kernel)
/-- The status in the text is dropped. -/
theorem checkType_wrong6 : ¬CheckTypeL (fun a => chT (checkType a)) := wr checkType_iff (k0, st "204 x", hs [("Content-Type", "a")]) (csW (int 204)) (by decide +kernel)
/-- A header with one member is passed over. -/
theorem checkType_wrong7 : ¬CheckTypeL (fun a => passes "ValueError" (checkType a)) := wr checkType_iff (k0, st "200 x", listV [V.list [st "a"]]) csW (by decide +kernel)
def CheckExcL (p : Kinds × V → M V) : Prop := Obeys CheckExcAt p
/-- None is refused. -/
theorem checkExc_wrong1 : ¬CheckExcL (fun a => if a.2 = .none then raise (assertT "exc_info (None) is not a tuple: <class 'NoneType'>") else checkExc a) := wr checkExc_iff (k0, .none) chW (by decide +kernel)
/-- A list is let through. -/
theorem checkExc_wrong2 : ¬CheckExcL (fun a => passes "AssertionError" (checkExc a)) := wr checkExc_iff (k0, listV []) chW (by decide +kernel)
/-- repr() is called only for the error. -/
theorem checkExc_wrong3 : ¬CheckExcL (fun a => faked (isFn "repr") (txt "r") (checkExc a)) := wr checkExc_iff (k0, V.list [.obj 5]) (slW [] [("repr", [ose])]) (by decide +kernel)
/-- Another text -/
theorem checkExc_wrong4 : ¬CheckExcL (fun a => chT (checkExc a)) := wr checkExc_iff (k0, .int 0) chW (by decide +kernel)
def CheckIterL (p : V → M V) : Prop := Obeys CheckIterAt p
def ciW (a : A) : World := slW [] [("isinstance", [a])]
/-- Only str is refused. -/
theorem checkIter_wrong1 : ¬CheckIterL (fun v => if isB v = true then return .none else checkIter v) := wr checkIter_iff (bytesV []) (ciW no) (by decide +kernel)
/-- An instance of a subclass is let through. -/
theorem checkIter_wrong2 : ¬CheckIterL (fun v => faked (isFn "isinstance") no (checkIter v)) := wr checkIter_iff me1 (ciW yes) (by decide +kernel)
/-- bytearray is refused, too. -/
theorem checkIter_wrong3 : ¬CheckIterL (fun v => if kindName v = cs "bytearray" then raise stringX else checkIter v) := wr checkIter_iff (rawV "bytearray" []) (ciW no) (by decide +kernel)
/-- Another text -/
theorem checkIter_wrong4 : ¬CheckIterL (fun v => chT (checkIter v)) := wr checkIter_iff (st "") (ciW no) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
