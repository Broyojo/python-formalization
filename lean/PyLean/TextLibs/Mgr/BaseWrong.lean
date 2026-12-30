import PyLean.TextLibs.Mp.TaskWrong
import PyLean.TextLibs.Mgr.Base

/-! Wrong functions that the laws of Mgr/Base.lean refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.Mgr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw (newList NewList newList_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw (errG ob yes_ no_ thenKeep)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

/-- What a wrong function is seen by, next to its answer and the log -/
def nsg : List String := ["self.typeid", "self.address", "self.id", "self.args"]
/-- A Token, or a RemoteError when args is given -/
def gS (l : List (String × V)) : S := have_ (l ++ [("self.typeid", st "Queue"), ("self.address", tup [st "h", .int 5]), ("self.id", st "7f"), ("self.args", tup [st "x"]), ("self.__class__.__name__", st "Token")])
def g0 : S := gS []
def ReduceArrayLaw (p : V → M V) : Prop := ∀ (a : V) w s, Usual w s → ReduceArrayAt a w s (p a w s)
theorem reduceArrayLaw : ReduceArrayLaw reduceArray := fun _ _ _ _ => reduceArray_iff.2 rfl
theorem reduceArray_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p a w s) ≠ look nsg (reduceArray a w s)) (u : Usual w s := by usual) : ¬ReduceArrayLaw p := fun L => law_wrong (fun _ _ _ => reduceArray_iff) nsg w s dif (L a w s u)
/-- The type code is lost. -/
theorem reduceArray_wrong1 : ¬ReduceArrayLaw (fun a => do let b ← method "tobytes" a []; return tup [cls "array.array", tup [b]]) := reduceArray_wrong (.obj 1) (tell [okS "i", ob 5]) (g0) (by decide +kernel)
/-- A list of the members -/
theorem reduceArray_wrong2 : ¬ReduceArrayLaw (fun a => do let t ← method "typecode" a []; let b ← method "tolist" a []; return tup [cls "array.array", tup [t, b]]) := reduceArray_wrong (.obj 1) (tell [okS "i", ob 5]) (g0) (by decide +kernel)
/-- The array itself -/
theorem reduceArray_wrong3 : ¬ReduceArrayLaw (fun a => return tup [cls "array.array", tup [a]]) := reduceArray_wrong (.obj 1) (tell [okS "i", ob 5]) (g0) (by decide +kernel)
/-- An exception is passed over. -/
theorem reduceArray_wrong4 : ¬ReduceArrayLaw (fun a => calm "ValueError" .none (reduceArray a)) := reduceArray_wrong (.obj 1) (tell [errG "ValueError"]) (g0) (by decide +kernel)
def RebuildAsListLaw (p : Nat → V → M V) : Prop := ∀ (a : V) w s, Usual w s → (∀ n, RebuildAsListAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem rebuildAsListLaw : RebuildAsListLaw rebuildAsList := fun a _ _ _ => ⟨fun _ => rebuildAsList_iff.2 rfl, rebuildAsList_settled a⟩
theorem rebuildAsList_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p 9 a w s) ≠ look nsg (rebuildAsList 9 a w s)) (u : Usual w s := by usual) : ¬RebuildAsListLaw p := fun L => law_wrong (fun _ _ _ => rebuildAsList_iff) nsg w s dif ((L a w s u).1 9)
/-- The object itself is kept. -/
theorem rebuildAsList_wrong1 : ¬RebuildAsListLaw (fun _ a => return tup [cls "list", tup [a]]) := rebuildAsList_wrong (tup [.int 1]) (tell []) (g0) (by decide +kernel)
/-- The list is no argument but the arguments. -/
theorem rebuildAsList_wrong2 : ¬RebuildAsListLaw (fun n a => do let l ← listOfAll n a; return tup [cls "list", l]) := rebuildAsList_wrong (tup [.int 1]) (tell []) (g0) (by decide +kernel)
/-- A tuple -/
theorem rebuildAsList_wrong3 : ¬RebuildAsListLaw (fun n a => do let l ← listOfAll n a; return tup [cls "list", tup [tup (mem l)]]) := rebuildAsList_wrong (tup [.int 1]) (tell []) (g0) (by decide +kernel)
/-- What is not iterable gives no member. -/
theorem rebuildAsList_wrong4 : ¬RebuildAsListLaw (fun n a => calm "TypeError" (tup [cls "list", tup [V.list []]]) (rebuildAsList n a)) := rebuildAsList_wrong (.int 1) (tell []) (g0) (by decide +kernel)
def TokInitLaw (p : V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) w s, Usual w s → TokInitAt a b c w s (p a b c w s)
theorem tokInitLaw : TokInitLaw tokInit := fun _ _ _ _ _ _ => tokInit_iff.2 rfl
theorem tokInit_wrong {p : V → V → V → M V} (a : V) (b : V) (c : V) (w : World) (s : S) (dif : look nsg (p a b c w s) ≠ look nsg (tokInit a b c w s)) (u : Usual w s := by usual) : ¬TokInitLaw p := fun L => law_wrong (fun _ _ _ => tokInit_iff) nsg w s dif (L a b c w s u)
/-- The address and the id change places. -/
theorem tokInit_wrong1 : ¬TokInitLaw (fun a b c => tokInit a c b) := tokInit_wrong (.int 1) (.int 2) (.int 3) (tell []) (g0) (by decide +kernel)
/-- The id is not kept. -/
theorem tokInit_wrong2 : ¬TokInitLaw (fun a b c => unsaved "self.id" (tokInit a b c)) := tokInit_wrong (.int 1) (.int 2) (.int 3) (tell []) (g0) (by decide +kernel)
/-- The id is the answer. -/
theorem tokInit_wrong3 : ¬TokInitLaw (fun a b c => thenGive (fun _ => c) (tokInit a b c)) := tokInit_wrong (.int 1) (.int 2) (.int 3) (tell []) (g0) (by decide +kernel)
def TokGetLaw (p : M V) : Prop := ∀ w s, Usual w s → TokGetAt w s (p w s)
theorem tokGetLaw : TokGetLaw tokGet := fun _ _ _ => tokGet_iff.2 rfl
theorem tokGet_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (tokGet w s)) (u : Usual w s := by usual) : ¬TokGetLaw p := fun L => law_wrong (fun _ _ _ => tokGet_iff) nsg w s dif (L w s u)
/-- The other order -/
theorem tokGet_wrong1 : ¬TokGetLaw (thenGive (fun r => tup (mem r).reverse) tokGet) := tokGet_wrong  (tell []) (g0) (by decide +kernel)
/-- The id is lost. -/
theorem tokGet_wrong2 : ¬TokGetLaw (thenGive (fun r => tup ((mem r).take 2)) tokGet) := tokGet_wrong  (tell []) (g0) (by decide +kernel)
/-- A list -/
theorem tokGet_wrong3 : ¬TokGetLaw (thenGive (fun r => V.list (mem r)) tokGet) := tokGet_wrong  (tell []) (g0) (by decide +kernel)
/-- None for a slot that is not set -/
theorem tokGet_wrong4 : ¬TokGetLaw (calm "AttributeError" .none tokGet) := tokGet_wrong  (tell []) (bare) (by decide +kernel)
def TokSetLaw (p : V → M V) : Prop := ∀ (a : V) w s, Usual w s → TokSetAt a w s (p a w s)
theorem tokSetLaw : TokSetLaw tokSet := fun _ _ _ _ => tokSet_iff.2 rfl
theorem tokSet_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p a w s) ≠ look nsg (tokSet a w s)) (u : Usual w s := by usual) : ¬TokSetLaw p := fun L => law_wrong (fun _ _ _ => tokSet_iff) nsg w s dif (L a w s u)
/-- What is too long is cut. -/
theorem tokSet_wrong1 : ¬TokSetLaw (fun v => tokSet (tup ((mem v).take 3))) := tokSet_wrong (tup [.int 1, .int 2, .int 3, .int 4]) (tell []) (g0) (by decide +kernel)
/-- The other order -/
theorem tokSet_wrong2 : ¬TokSetLaw (fun v => tokSet (tup (mem v).reverse)) := tokSet_wrong (tup [.int 1, .int 2, .int 3]) (tell []) (g0) (by decide +kernel)
/-- The first is kept before the others are looked at. -/
theorem tokSet_wrong3 : ¬TokSetLaw (fun v => do let _ ← keep [("self.typeid", (mem v).headD .none)]; tokSet v) := tokSet_wrong (tup [.int 1, .int 2]) (tell []) (g0) (by decide +kernel)
/-- What is too short is passed over. -/
theorem tokSet_wrong4 : ¬TokSetLaw (fun v => calm "ValueError" .none (tokSet v)) := tokSet_wrong (tup [.int 1, .int 2]) (tell []) (g0) (by decide +kernel)
def TokReprLaw (p : M V) : Prop := ∀ w s, Usual w s → TokReprAt w s (p w s)
theorem tokReprLaw : TokReprLaw tokRepr := fun _ _ _ => tokRepr_iff.2 rfl
theorem tokRepr_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (tokRepr w s)) (u : Usual w s := by usual) : ¬TokReprLaw p := fun L => law_wrong (fun _ _ _ => tokRepr_iff) nsg w s dif (L w s u)
/-- Only the name of the class -/
theorem tokRepr_wrong1 : ¬TokReprLaw (do let c ← glob "self.__class__.__name__"; return c) := tokRepr_wrong  (tell []) (g0) (by decide +kernel)
/-- The texts and not their repr -/
theorem tokRepr_wrong2 : ¬TokReprLaw (thenGive (fun r => .str (((textOf r).getD []).filter (· ≠ 39))) tokRepr) := tokRepr_wrong  (tell []) (g0) (by decide +kernel)
/-- The name Token for a subclass too -/
theorem tokRepr_wrong3 : ¬TokReprLaw (return st "Token(typeid='Queue', address=('h', 5), id='7f')") := tokRepr_wrong  (tell []) (gS [("self.__class__.__name__", st "Sub")]) (by decide +kernel)
/-- The bracket is not closed. -/
theorem tokRepr_wrong4 : ¬TokReprLaw (thenGive (fun r => .str (((textOf r).getD []).dropLast)) tokRepr) := tokRepr_wrong  (tell []) (g0) (by decide +kernel)
def DispatchMLaw (p : V → V → V → O → O → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : O) (e : O) w s, Usual w s → DispatchMAt a b c d e w s (p a b c d e w s)
theorem dispatchMLaw : DispatchMLaw dispatchM := fun _ _ _ _ _ _ _ _ => dispatchM_iff.2 rfl
theorem dispatchM_wrong {p : V → V → V → O → O → M V} (a : V) (b : V) (c : V) (d : O) (e : O) (w : World) (s : S) (dif : look nsg (p a b c d e w s) ≠ look nsg (dispatchM a b c d e w s)) (u : Usual w s := by usual) : ¬DispatchMLaw p := fun L => law_wrong (fun _ _ _ => dispatchM_iff) nsg w s dif (L a b c d e w s u)
/-- The arguments by name are lost. -/
theorem dispatchM_wrong1 : ¬DispatchMLaw (fun c i n a _ => dispatchM c i n a none) := dispatchM_wrong (.obj 1) (.int 2) (st "get") none (some (dictV [(st "a", .int 2)])) (tell [okN, okV (tup [st "#RETURN", .int 5])]) (g0) (by decide +kernel)
/-- None when no arguments are given -/
theorem dispatchM_wrong2 : ¬DispatchMLaw (fun c i n a k => dispatchM c i n (some (a.getD .none)) k) := dispatchM_wrong (.obj 1) (.int 2) (st "get") none none (tell [okN, okV (tup [st "#RETURN", .int 5])]) (g0) (by decide +kernel)
/-- The exception is the answer. -/
theorem dispatchM_wrong3 : ¬DispatchMLaw (fun c i n a k => tryX (dispatchM c i n a k) ["ValueError"] fun e => return excV e) := dispatchM_wrong (.obj 1) (.int 2) (st "get") none none (tell [okN, okV (tup [st "#ERROR", .int 5]), okV (exc "ValueError")]) (g0) (by decide +kernel)
/-- Another kind of message is no error. -/
theorem dispatchM_wrong4 : ¬DispatchMLaw (fun c i n a k => do let _ ← method "send" c [tup [i, n, a.getD (tup []), k.getD (dictV [])]]; let r ← method "recv" c []; return (mem r).getD 1 .none) := dispatchM_wrong (.obj 1) (.int 2) (st "get") none none (tell [okN, okV (tup [st "#ERROR", .int 5]), okV (exc "ValueError")]) (g0) (by decide +kernel)
/-- The id is lost. -/
theorem dispatchM_wrong5 : ¬DispatchMLaw (fun c _ n a k => dispatchM c .none n a k) := dispatchM_wrong (.obj 1) (.int 2) (st "get") none none (tell [okN, okV (tup [st "#RETURN", .int 5])]) (g0) (by decide +kernel)
def ConvertToErrorLaw (p : V → V → M V) : Prop := ∀ (a : V) (b : V) w s, Usual w s → ConvertToErrorAt a b w s (p a b w s)
theorem convertToErrorLaw : ConvertToErrorLaw convertToError := fun _ _ _ _ _ => convertToError_iff.2 rfl
theorem convertToError_wrong {p : V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsg (p a b w s) ≠ look nsg (convertToError a b w s)) (u : Usual w s := by usual) : ¬ConvertToErrorLaw p := fun L => law_wrong (fun _ _ _ => convertToError_iff) nsg w s dif (L a b w s u)
/-- Nothing is said of what cannot be sent. -/
theorem convertToError_wrong1 : ¬ConvertToErrorLaw (fun k r => convertToError (if k = st "#UNSERIALIZABLE" then st "#TRACEBACK" else k) r) := convertToError_wrong (st "#UNSERIALIZABLE") (st "x") (tell []) (g0) (by decide +kernel)
/-- A result that is no text is made one. -/
theorem convertToError_wrong2 : ¬ConvertToErrorLaw (fun k r => convertToError k (if r = .int 5 then st "5" else r)) := convertToError_wrong (st "#TRACEBACK") (.int 5) (tell []) (g0) (by decide +kernel)
/-- An unknown kind gives the result. -/
theorem convertToError_wrong3 : ¬ConvertToErrorLaw (fun k r => convertToError (if k = st "#X" then st "#ERROR" else k) r) := convertToError_wrong (st "#X") (.int 5) (tell []) (g0) (by decide +kernel)
/-- The ValueError is raised. -/
theorem convertToError_wrong4 : ¬ConvertToErrorLaw (fun k r => do let e ← convertToError k r; raiseIt e) := convertToError_wrong (st "#X") (.int 5) (tell []) (g0) (by decide +kernel)
/-- The kind is lost in the message. -/
theorem convertToError_wrong5 : ¬ConvertToErrorLaw (fun k r => says "TypeError" "Result 5 is not str" (convertToError k r)) := convertToError_wrong (st "#TRACEBACK") (.int 5) (tell []) (g0) (by decide +kernel)
def RemoteStrLaw (p : M V) : Prop := ∀ w s, Usual w s → RemoteStrAt w s (p w s)
theorem remoteStrLaw : RemoteStrLaw remoteStr := fun _ _ _ => remoteStr_iff.2 rfl
theorem remoteStr_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (remoteStr w s)) (u : Usual w s := by usual) : ¬RemoteStrLaw p := fun L => law_wrong (fun _ _ _ => remoteStr_iff) nsg w s dif (L w s u)
/-- No line feed at the beginning -/
theorem remoteStr_wrong1 : ¬RemoteStrLaw (thenGive (fun r => .str (((textOf r).getD []).drop 1)) remoteStr) := remoteStr_wrong  (tell []) (g0) (by decide +kernel)
/-- 76 dashes at the end -/
theorem remoteStr_wrong2 : ¬RemoteStrLaw (thenGive (fun r => .str (((textOf r).getD []) ++ [45])) remoteStr) := remoteStr_wrong  (tell []) (g0) (by decide +kernel)
/-- The text alone -/
theorem remoteStr_wrong3 : ¬RemoteStrLaw (do let a ← ownA "self.args" "RemoteError"; return (mem a).headD .none) := remoteStr_wrong  (tell []) (g0) (by decide +kernel)
/-- An empty text without arguments -/
theorem remoteStr_wrong4 : ¬RemoteStrLaw (calm "IndexError" (st "") remoteStr) := remoteStr_wrong  (tell []) (gS [("self.args", tup [])]) (by decide +kernel)
def AllMethodsLaw (p : Nat → V → M V) : Prop := ∀ (a : V) w s, Usual w s → (∀ n, AllMethodsAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem allMethodsLaw : AllMethodsLaw allMethods := fun a _ _ _ => ⟨fun _ => allMethods_iff.2 rfl, allMethods_settled a⟩
theorem allMethods_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p 9 a w s) ≠ look nsg (allMethods 9 a w s)) (u : Usual w s := by usual) : ¬AllMethodsLaw p := fun L => law_wrong (fun _ _ _ => allMethods_iff) nsg w s dif ((L a w s u).1 9)
/-- Each name -/
theorem allMethods_wrong1 : ¬AllMethodsLaw (fun _ o => call "dir" [o]) := allMethods_wrong (.obj 1) (tell [okV (V.list [st "a"]), ob 3, no_]) (g0) (by decide +kernel)
/-- The methods and not their names -/
theorem allMethods_wrong2 : ¬AllMethodsLaw (fun n o => thenGive (fun _ => V.list [.obj 3]) (allMethods n o)) := allMethods_wrong (.obj 1) (tell [okV (V.list [st "a"]), ob 3, yes_]) (g0) (by decide +kernel)
/-- An attribute that raises ends the list. -/
theorem allMethods_wrong3 : ¬AllMethodsLaw (fun n o => calm "ValueError" (V.list []) (allMethods n o)) := allMethods_wrong (.obj 1) (tell [okV (V.list [st "a"]), errG "ValueError"]) (g0) (by decide +kernel)
/-- The other order -/
theorem allMethods_wrong4 : ¬AllMethodsLaw (fun n o => thenGive (fun r => V.list (mem r).reverse) (allMethods n o)) := allMethods_wrong (.obj 1) (tell [okV (V.list [st "a", st "b"]), ob 3, yes_, ob 4, yes_]) (g0) (by decide +kernel)
def PublicMethodsLaw (p : Nat → V → M V) : Prop := ∀ (a : V) w s, Usual w s → (∀ n, PublicMethodsAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem publicMethodsLaw : PublicMethodsLaw publicMethods := fun a _ _ _ => ⟨fun _ => publicMethods_iff.2 rfl, publicMethods_settled a⟩
theorem publicMethods_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p 9 a w s) ≠ look nsg (publicMethods 9 a w s)) (u : Usual w s := by usual) : ¬PublicMethodsLaw p := fun L => law_wrong (fun _ _ _ => publicMethods_iff) nsg w s dif ((L a w s u).1 9)
/-- Those with _ too -/
theorem publicMethods_wrong1 : ¬PublicMethodsLaw (fun _ o => call "all_methods" [o]) := publicMethods_wrong (.obj 1) (tell [okV (V.list [st "a", st "_b"])]) (g0) (by decide +kernel)
/-- Only those with two _ go. -/
theorem publicMethods_wrong2 : ¬PublicMethodsLaw (fun _ o => do let d ← call "all_methods" [o]; return V.list ((mem d).filter fun x => ((textOf x).getD []).take 2 ≠ cs "__")) := publicMethods_wrong (.obj 1) (tell [okV (V.list [st "_b"])]) (g0) (by decide +kernel)
/-- An empty name ends the list. -/
theorem publicMethods_wrong3 : ¬PublicMethodsLaw (fun n o => calm "IndexError" (V.list []) (publicMethods n o)) := publicMethods_wrong (.obj 1) (tell [okV (V.list [st ""])]) (g0) (by decide +kernel)
/-- All names of dir(obj), whether they can be called or not -/
theorem publicMethods_wrong4 : ¬PublicMethodsLaw (fun n o => do let d ← call "dir" [o]; return d) := publicMethods_wrong (.obj 1) (tell [okV (V.list [st "a"])]) (g0) (by decide +kernel)
/-- What is registered for pickling, and Token -/
def MgrPickleHere : Prop := ReduceArrayLaw reduceArray ∧ RebuildAsListLaw rebuildAsList ∧ TokInitLaw tokInit ∧ TokGetLaw tokGet ∧ TokSetLaw tokSet ∧ TokReprLaw tokRepr
theorem mgrPickleHere : MgrPickleHere := ⟨reduceArrayLaw, rebuildAsListLaw, tokInitLaw, tokGetLaw, tokSetLaw, tokReprLaw⟩
/-- The messages and their errors -/
def MgrMessageHere : Prop := DispatchMLaw dispatchM ∧ ConvertToErrorLaw convertToError ∧ RemoteStrLaw remoteStr
theorem mgrMessageHere : MgrMessageHere := ⟨dispatchMLaw, convertToErrorLaw, remoteStrLaw⟩
/-- The names of the methods -/
def MgrMethodsHere : Prop := AllMethodsLaw allMethods ∧ PublicMethodsLaw publicMethods
theorem mgrMethodsHere : MgrMethodsHere := ⟨allMethodsLaw, publicMethodsLaw⟩

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.Mgr
