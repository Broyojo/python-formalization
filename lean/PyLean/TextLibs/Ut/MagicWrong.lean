import PyLean.TextLibs.Ut.DictPatchWrong
import PyLean.TextLibs.Ut.Magic

/-! The laws of Ut/Magic.lean (the magic methods of Lib/unittest/mock.py, PropertyMock and _AsyncIterator), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def mgW : World := ckW []

/-! ### _get_method and the side effects -/
def GetMethodL (p : V × V → M V) : Prop := Obeys (fun a _ => GetMethodAt a.1 a.2) p
def getMethodA (a : V × V) : M V := getMethod a.1 a.2
theorem getMethod_law : GetMethodL getMethodA := obeys fun _ _ _ _ => getMethod_iff
theorem getMethod_wrong {p} (a) (d : look clNs (p a mgW ab) ≠ look clNs (getMethodA a mgW ab)) : ¬GetMethodL p := not_obeys (f := getMethodA) (fun _ _ _ _ => getMethod_iff) clNs a mgW ab d
/-- The name stays "method". -/
theorem getMethod_wrong1 : ¬GetMethodL (fun a => getMethodA (st "method", a.2)) := getMethod_wrong (st "__len__", .obj 2) (by decide +kernel)
theorem getMethod_wrong2 : ¬GetMethodL (fun a => return a.2) := getMethod_wrong (st "__len__", .obj 2) (by decide +kernel)
/-- A name that is no text is left out. -/
theorem getMethod_wrong3 : ¬GetMethodL (fun a => quiet (getMethodA a)) := getMethod_wrong (.int 1, .obj 2) (by decide +kernel)
def TheMethodL (p : (V × V) × List V × Names → M V) : Prop := Obeys (fun a w s y => Called a.1.1 (a.1.2 :: a.2.1) a.2.2 w s y fun v s => y = (.ok v, s)) p
def theMethodA (a : (V × V) × List V × Names) : M V := theMethod a.1.1 a.1.2 a.2.1 a.2.2
def tmA : (V × V) × List V × Names := ((.obj 2, me1), [.int 2], [(cs "k", .int 3)])
theorem theMethod_law : TheMethodL theMethodA := obeys fun _ _ _ _ => called_end
theorem theMethod_wrong {p} (d : look clNs (p tmA deW ab) ≠ look clNs (theMethodA tmA deW ab)) : ¬TheMethodL p := not_obeys (f := theMethodA) (fun _ _ _ _ => called_end) clNs _ deW ab d
/-- self is not passed on. -/
theorem theMethod_wrong1 : ¬TheMethodL (fun a => callV a.1.1 a.2.1 a.2.2) := theMethod_wrong (by decide +kernel)
theorem theMethod_wrong2 : ¬TheMethodL (fun a => theMethodA (a.1, a.2.1, [])) := theMethod_wrong (by decide +kernel)
theorem theMethod_wrong3 : ¬TheMethodL (fun a => quiet (theMethodA a)) := theMethod_wrong (by decide +kernel)
/-- What `_get_<n>(self)` gives: the function m, which holds self -/
def SideL (n m : String) (p : V → M V) : Prop := Obeys (fun a _ s y => y = (.ok (.cons (.meth (cs (n ++ ".<locals>." ++ m))) (.cons a .nil)), s)) p
theorem side_law {n m} : SideL n m (getSide n m) := obeys fun _ _ _ _ => Iff.rfl
def OnePairL (F : V → V → World → S → R V → Prop) (p : V × V → M V) : Prop := Obeys (fun a => F a.1 a.2) p
def eqA (a : V × V) : M V := eqInner a.1 a.2
def neA (a : V × V) : M V := neInner a.1 a.2
theorem eq_law : OnePairL EqInnerAt eqA := obeys fun _ _ _ _ => eqInner_iff
theorem ne_law : OnePairL NeInnerAt neA := obeys fun _ _ _ _ => neInner_iff
def sdW (v : V) : World := ckW [("__eq__", o 5), ("__ne__", o 5), ("__iter__", o 5), ("__aiter__", o 5), ("_mock_return_value", .ok v)] [] [("iter", o 6), ("_AsyncIterator", o 7)]
theorem eq_wrong {p} (b v : V) (d : look clNs (p (me1, b) (sdW v) ab) ≠ look clNs (eqA (me1, b) (sdW v) ab)) : ¬OnePairL EqInnerAt p := not_obeys (f := eqA) (fun _ _ _ _ => eqInner_iff) clNs _ _ ab d
theorem ne_wrong {p} (b v : V) (d : look clNs (p (me1, b) (sdW v) ab) ≠ look clNs (neA (me1, b) (sdW v) ab)) : ¬OnePairL NeInnerAt p := not_obeys (f := neA) (fun _ _ _ _ => neInner_iff) clNs _ _ ab d
/-- False for another object: the other side is not asked. -/
theorem eq_wrong1 : ¬OnePairL EqInnerAt (fun a => do let r ← eqA a; return if r = niV then .bool false else r) := eq_wrong (.obj 2) defaultV (by decide +kernel)
/-- The return value that was set is not looked at. -/
theorem eq_wrong2 : ¬OnePairL EqInnerAt (fun a => do let _ ← eqA a; return if a.1 = a.2 then .bool true else niV) := eq_wrong (.obj 2) (.int 5) (by decide +kernel)
theorem eq_wrong3 : ¬OnePairL EqInnerAt neA := eq_wrong me1 defaultV (by decide +kernel)
/-- As __eq__ does it: the return value, not DEFAULT -/
theorem ne_wrong1 : ¬OnePairL NeInnerAt (fun a => do let r ← readP (← readP a.1 "__ne__") "_mock_return_value"; if r ≠ defaultV then return r else if a.1 = a.2 then return .bool false else return niV) := ne_wrong (.obj 2) (.int 5) (by decide +kernel)
theorem ne_wrong2 : ¬OnePairL NeInnerAt (fun a => do let r ← neA a; return if r = niV then .bool true else r) := ne_wrong (.obj 2) defaultV (by decide +kernel)
theorem ne_wrong3 : ¬OnePairL NeInnerAt eqA := ne_wrong me1 defaultV (by decide +kernel)
theorem iter_law : Obeys IterInnerAt iterInner := obeys fun _ _ _ _ => iterInner_iff
theorem aiter_law : Obeys AiterInnerAt aiterInner := obeys fun _ _ _ _ => aiterInner_iff
theorem iter_wrong {p} (v : V) (d : look clNs (p me1 (sdW v) ab) ≠ look clNs (iterInner me1 (sdW v) ab)) : ¬Obeys IterInnerAt p := not_obeys (f := iterInner) (fun _ _ _ _ => iterInner_iff) clNs _ _ ab d
theorem aiter_wrong {p} (v : V) (d : look clNs (p me1 (sdW v) ab) ≠ look clNs (aiterInner me1 (sdW v) ab)) : ¬Obeys AiterInnerAt p := not_obeys (f := aiterInner) (fun _ _ _ _ => aiterInner_iff) clNs _ _ ab d
/-- The return value itself, without iter() -/
theorem iter_wrong1 : ¬Obeys IterInnerAt (fun a => do let r ← readP (← readP a "__iter__") "_mock_return_value"; if r = defaultV then call "iter" [listV []] else return r) := iter_wrong (.obj 8) (by decide +kernel)
theorem iter_wrong2 : ¬Obeys IterInnerAt (fun a => do let r ← readP (← readP a "__iter__") "_mock_return_value"; call "iter" [r]) := iter_wrong defaultV (by decide +kernel)
theorem iter_wrong3 : ¬Obeys IterInnerAt (fun a => do let _ ← iterInner a; call "iter" [listV []]) := iter_wrong (.obj 8) (by decide +kernel)
theorem aiter_wrong1 : ¬Obeys AiterInnerAt (fun a => do let r ← readP (← readP a "__aiter__") "_mock_return_value"; if r = defaultV then call "iter" [listV []] else call "iter" [r]) := aiter_wrong (.obj 8) (by decide +kernel)
theorem aiter_wrong2 : ¬Obeys AiterInnerAt (fun a => do let r ← readP (← readP a "__aiter__") "_mock_return_value"; call "_AsyncIterator" [← call "iter" [r]]) := aiter_wrong defaultV (by decide +kernel)
theorem aiter_wrong3 : ¬Obeys AiterInnerAt (fun a => do let r ← readP (← readP a "__aiter__") "_mock_return_value"; call "_AsyncIterator" [r]) := aiter_wrong (.obj 8) (by decide +kernel)

/-! ### _set_return_value -/
def SetMagicsL (p : V × V × V → M V) : Prop := Obeys (fun a => SetMagicsAt a.1 a.2.1 a.2.2) p
def setMagicsA (a : V × V × V) : M V := setMagics a.1 a.2.1 a.2.2
theorem setMagics_law : SetMagicsL setMagicsA := obeys fun _ _ _ _ => setMagics_iff
theorem setMagics_wrong {p} (n : V) (d : look clNs (p (me1, .obj 2, n) mgW ab) ≠ look clNs (setMagicsA (me1, .obj 2, n) mgW ab)) : ¬SetMagicsL p := not_obeys (f := setMagicsA) (fun _ _ _ _ => setMagics_iff) clNs _ mgW ab d
/-- __bool__ gives False: a mock would be false. -/
theorem setMagics_wrong1 : ¬SetMagicsL (fun a => if a.2.2 = st "__bool__" then lost (setV a.2.1 "return_value" (.bool false)) else setMagicsA a) := setMagics_wrong (st "__bool__") (by decide +kernel)
/-- __hash__ gives one fixed number. -/
theorem setMagics_wrong2 : ¬SetMagicsL (fun a => if a.2.2 = st "__hash__" then lost (setV a.2.1 "return_value" (.int 0)) else setMagicsA a) := setMagics_wrong (st "__hash__") (by decide +kernel)
/-- __iter__ gets a return value: the second loop over a mock finds nothing. -/
theorem setMagics_wrong3 : ¬SetMagicsL (fun a => altered (renamed "setattr" fun c => { c with args := [a.2.1, st "return_value"] ++ c.args.drop 2 }) (setMagicsA a)) := setMagics_wrong (st "__iter__") (by decide +kernel)
/-- An unknown name is an error. -/
theorem setMagics_wrong4 : ¬SetMagicsL (fun a => if a.2.2 = st "__add__" then raise (builtinX "KeyError" [] (cs "'__add__'")) else setMagicsA a) := setMagics_wrong (st "__add__") (by decide +kernel)
theorem setMagics_wrong5 : ¬SetMagicsL (fun a => quiet (setMagicsA a)) := setMagics_wrong (listV []) (by decide +kernel)

/-! ### MagicMixin, MagicMock -/
abbrev SelfArgs := V × List V × Names
def MxInitL (p : SelfArgs → M V) : Prop := Obeys (fun a => MxInitAt a.1 a.2.1 a.2.2) p
def mxInitA (a : SelfArgs) : M V := mxInit a.1 a.2.1 a.2.2
theorem mxInit_law : MxInitL mxInitA := obeys fun _ _ _ _ => mxInit_iff
def mxW : World := ckW [("_mock_set_magics", o 5), ("__init__", o 6), ("_mock_add_spec", o 7), ("_mock_name", .ok (st "__str__"))] [] [("_safe_super", o 8), ("_is_magic", yes)]
theorem mxInit_wrong {p} (d : look clNs (p (me1, [.int 1], [(cs "k", .int 2)]) mxW ab) ≠ look clNs (mxInitA (me1, [.int 1], [(cs "k", .int 2)]) mxW ab)) : ¬MxInitL p := not_obeys (f := mxInitA) (fun _ _ _ _ => mxInit_iff) clNs _ mxW ab d
/-- The magic methods are made once, behind __init__. -/
theorem mxInit_wrong1 : ¬MxInitL (fun a => do let p ← call "_safe_super" [cls "MagicMixin", a.1]; let _ ← methK p "__init__" a.2.1 a.2.2; lost (meth a.1 "_mock_set_magics")) := mxInit_wrong (by decide +kernel)
theorem mxInit_wrong2 : ¬MxInitL (fun a => do let _ ← meth a.1 "_mock_set_magics"; let p ← call "_safe_super" [cls "MagicMixin", a.1]; lost (methK p "__init__" a.2.1 a.2.2)) := mxInit_wrong (by decide +kernel)
theorem mxInit_wrong3 : ¬MxInitL (fun a => mxInitA (a.1, a.2.1, [])) := mxInit_wrong (by decide +kernel)
def MxSpecL (p : V × V × Option V → M V) : Prop := Obeys (fun a => MxSpecAt a.1 a.2.1 a.2.2) p
def mxSpecA (a : V × V × Option V) : M V := mxSpec a.1 a.2.1 a.2.2
theorem mxSpec_law : MxSpecL mxSpecA := obeys fun _ _ _ _ => mxSpec_iff
theorem mxSpec_wrong {p} (b) (d : look clNs (p (me1, .obj 2, b) mxW ab) ≠ look clNs (mxSpecA (me1, .obj 2, b) mxW ab)) : ¬MxSpecL p := not_obeys (f := mxSpecA) (fun _ _ _ _ => mxSpec_iff) clNs _ mxW ab d
/-- spec_set=True is the default. -/
theorem mxSpec_wrong1 : ¬MxSpecL (fun a => mxSpecA (a.1, a.2.1, some (dflt a.2.2 (.bool true)))) := mxSpec_wrong none (by decide +kernel)
theorem mxSpec_wrong2 : ¬MxSpecL (fun a => mxSpecA (a.1, a.2.1, none)) := mxSpec_wrong (some (.bool true)) (by decide +kernel)
/-- The magic methods stay as they were. -/
theorem mxSpec_wrong3 : ¬MxSpecL (fun a => lost (meth a.1 "_mock_add_spec" [a.2.1, dflt a.2.2 (.bool false)])) := mxSpec_wrong none (by decide +kernel)
def MxResetL (p : (V × Option V) × List V × Names → M V) : Prop := Obeys (fun a => MxResetAt a.1.1 a.2.1 a.1.2 a.2.2) p
def mxResetA (a : (V × Option V) × List V × Names) : M V := mxReset a.1.1 a.2.1 a.1.2 a.2.2
theorem mxReset_law : MxResetL mxResetA := obeys fun _ _ _ _ => mxReset_iff
theorem mxReset_wrong {p} (r) (d : look clNs (p ((me1, r), [.int 1], [(cs "k", .int 2)]) mxW ab) ≠ look clNs (mxResetA ((me1, r), [.int 1], [(cs "k", .int 2)]) mxW ab)) : ¬MxResetL p := not_obeys (f := mxResetA) (fun _ _ _ _ => mxReset_iff) clNs _ mxW ab d
/-- A magic method loses its return value. -/
theorem mxReset_wrong1 : ¬MxResetL (fun a => altered (renamed "super().reset_mock" fun c => { c with kw := (cs "return_value", dflt a.1.2 (.bool false)) :: a.2.2 }) (mxResetA a)) := mxReset_wrong (some (.bool true)) (by decide +kernel)
theorem mxReset_wrong2 : ¬MxResetL (fun a => mxResetA ((a.1.1, some (dflt a.1.2 (.bool true))), a.2)) := mxReset_wrong none (by decide +kernel)
theorem mxReset_wrong3 : ¬MxResetL (fun a => mxResetA (a.1, [], a.2.2)) := mxReset_wrong none (by decide +kernel)

/-! ### MagicProxy, PropertyMock, _AsyncIterator -/
def PxInitL (p : V × V × V → M V) : Prop := Obeys (fun a => PxInitAt a.1 a.2.1 a.2.2) p
def pxInitA (a : V × V × V) : M V := pxInit a.1 a.2.1 a.2.2
theorem pxInit_law : PxInitL pxInitA := obeys fun _ _ _ _ => pxInit_iff
theorem pxInit_wrong {p} (d : look clNs (p (me1, st "a", .obj 2) mgW ab) ≠ look clNs (pxInitA (me1, st "a", .obj 2) mgW ab)) : ¬PxInitL p := not_obeys (f := pxInitA) (fun _ _ _ _ => pxInit_iff) clNs _ mgW ab d
theorem pxInit_wrong1 : ¬PxInitL (fun a => pxInitA (a.1, a.2.2, a.2.1)) := pxInit_wrong (by decide +kernel)
theorem pxInit_wrong2 : ¬PxInitL (fun a => lost (setV a.1 "name" a.2.1)) := pxInit_wrong (by decide +kernel)
theorem pxInit_wrong3 : ¬PxInitL (fun a => do let _ ← setV a.1 "_name" a.2.1; lost (setV a.1 "parent" a.2.2)) := pxInit_wrong (by decide +kernel)
theorem pxMake_law : Obeys PxMakeAt pxMake := obeys fun _ _ _ _ => pxMake_iff
def pxW : World := ckW [("name", .ok (st "__len__")), ("parent", o 3), ("_get_child_mock", o 4), ("create_mock", o 6)] [(.obj 4, o 5), (.obj 6, o 7), (me1, o 9)] [("MagicMock", o 8)]
theorem pxMake_wrong {p} (d : look clNs (p me1 pxW ab) ≠ look clNs (pxMake me1 pxW ab)) : ¬Obeys PxMakeAt p := not_obeys (f := pxMake) (fun _ _ _ _ => pxMake_iff) clNs _ pxW ab d
/-- The mock is not kept: each access makes another one. -/
theorem pxMake_wrong1 : ¬Obeys PxMakeAt (fun a => without "setattr" (pxMake a)) := pxMake_wrong (by decide +kernel)
/-- len(mock) would give a mock. -/
theorem pxMake_wrong2 : ¬Obeys PxMakeAt (fun a => without "_set_return_value" (pxMake a)) := pxMake_wrong (by decide +kernel)
theorem pxMake_wrong3 : ¬Obeys PxMakeAt (fun a => lost (pxMake a)) := pxMake_wrong (by decide +kernel)
def GetL (F : V → V → Option V → World → S → R V → Prop) (p : V × V × Option V → M V) : Prop := Obeys (fun a => F a.1 a.2.1 a.2.2) p
def pxGetA (a : V × V × Option V) : M V := pxGet a.1 a.2.1 a.2.2
def prGetA (a : V × V × Option V) : M V := prGet a.1 a.2.1 a.2.2
theorem pxGet_law : GetL PxGetAt pxGetA := obeys fun _ _ _ _ => pxGet_iff
theorem prGet_law : GetL PrGetAt prGetA := obeys fun _ _ _ _ => prGet_iff
theorem pxGet_wrong {p} (d : look clNs (p (me1, .obj 2, none) pxW ab) ≠ look clNs (pxGetA (me1, .obj 2, none) pxW ab)) : ¬GetL PxGetAt p := not_obeys (f := pxGetA) (fun _ _ _ _ => pxGet_iff) clNs _ pxW ab d
theorem prGet_wrong {p} (d : look clNs (p (me1, .obj 2, none) pxW ab) ≠ look clNs (prGetA (me1, .obj 2, none) pxW ab)) : ¬GetL PrGetAt p := not_obeys (f := prGetA) (fun _ _ _ _ => prGet_iff) clNs _ pxW ab d
/-- The proxy itself -/
theorem pxGet_wrong1 : ¬GetL PxGetAt (fun a => return a.1) := pxGet_wrong (by decide +kernel)
theorem pxGet_wrong2 : ¬GetL PxGetAt (fun a => meth a.1 "create_mock" [a.2.1]) := pxGet_wrong (by decide +kernel)
theorem pxGet_wrong3 : ¬GetL PxGetAt (fun a => lost (pxGetA a)) := pxGet_wrong (by decide +kernel)
theorem prGet_wrong1 : ¬GetL PrGetAt (fun a => return a.1) := prGet_wrong (by decide +kernel)
/-- The object is passed on. -/
theorem prGet_wrong2 : ¬GetL PrGetAt (fun a => callV a.1 [a.2.1]) := prGet_wrong (by decide +kernel)
theorem prGet_wrong3 : ¬GetL PrGetAt (fun a => lost (prGetA a)) := prGet_wrong (by decide +kernel)
def PrChildL (p : V × Names → M V) : Prop := Obeys (fun a => PrChildAt a.1 a.2) p
def prChildA (a : V × Names) : M V := prChild a.1 a.2
theorem prChild_law : PrChildL prChildA := obeys fun _ _ _ _ => Iff.rfl
theorem prChild_wrong {p} (d : look clNs (p (me1, [(cs "k", .int 2)]) pxW ab) ≠ look clNs (prChildA (me1, [(cs "k", .int 2)]) pxW ab)) : ¬PrChildL p := not_obeys (f := prChildA) (fun _ _ _ _ => Iff.rfl) clNs _ pxW ab d
/-- A child of a PropertyMock is a PropertyMock. -/
theorem prChild_wrong1 : ¬PrChildL (fun a => call "PropertyMock" [] a.2) := prChild_wrong (by decide +kernel)
theorem prChild_wrong2 : ¬PrChildL (fun a => prChildA (a.1, [])) := prChild_wrong (by decide +kernel)
theorem prChild_wrong3 : ¬PrChildL (fun a => lost (prChildA a)) := prChild_wrong (by decide +kernel)
def PrSetL (p : V × V × V → M V) : Prop := Obeys (fun a => PrSetAt a.1 a.2.1 a.2.2) p
def prSetA (a : V × V × V) : M V := prSet a.1 a.2.1 a.2.2
theorem prSet_law : PrSetL prSetA := obeys fun _ _ _ _ => prSet_iff
theorem prSet_wrong {p} (d : look clNs (p (me1, .obj 2, .int 5) pxW ab) ≠ look clNs (prSetA (me1, .obj 2, .int 5) pxW ab)) : ¬PrSetL p := not_obeys (f := prSetA) (fun _ _ _ _ => prSet_iff) clNs _ pxW ab d
theorem prSet_wrong1 : ¬PrSetL (fun a => callV a.1 [a.2.2]) := prSet_wrong (by decide +kernel)
theorem prSet_wrong2 : ¬PrSetL (fun a => lost (callV a.1 [a.2.1, a.2.2])) := prSet_wrong (by decide +kernel)
theorem prSet_wrong3 : ¬PrSetL (fun a => lost (setV a.1 "return_value" a.2.2)) := prSet_wrong (by decide +kernel)
def AiInitL (p : V × V → M V) : Prop := Obeys (fun a => AiInitAt a.1 a.2) p
def aiInitA (a : V × V) : M V := aiInit a.1 a.2
theorem aiInit_law : AiInitL aiInitA := obeys fun _ _ _ _ => aiInit_iff
def anW : World := ckW [("iterator", o 5), ("__dict__", o 6)] [] [("NonCallableMock", o 7), ("next", .error (builtinX "StopIteration" []))]
theorem aiInit_wrong {p} (d : look clNs (p (me1, .obj 2) anW ab) ≠ look clNs (aiInitA (me1, .obj 2) anW ab)) : ¬AiInitL p := not_obeys (f := aiInitA) (fun _ _ _ _ => aiInit_iff) clNs _ anW ab d
/-- CO_COROUTINE, 128 -/
theorem aiInit_wrong1 : ¬AiInitL (fun a => altered (renamed "setattr" fun c => if c.args = [.obj 7, st "co_flags", .int 256] then { c with args := [.obj 7, st "co_flags", .int 128] } else c) (aiInitA a)) := aiInit_wrong (by decide +kernel)
theorem aiInit_wrong2 : ¬AiInitL (fun a => lost (setV a.1 "iterator" a.2)) := aiInit_wrong (by decide +kernel)
theorem aiInit_wrong3 : ¬AiInitL (fun a => altered (renamed "NonCallableMock" fun c => { c with kw := [] }) (aiInitA a)) := aiInit_wrong (by decide +kernel)
theorem aiNext_law : Obeys AiNextAt aiNext := obeys fun _ _ _ _ => aiNext_iff
theorem aiNext_wrong {p} (d : look clNs (p me1 anW ab) ≠ look clNs (aiNext me1 anW ab)) : ¬Obeys AiNextAt p := not_obeys (f := aiNext) (fun _ _ _ _ => aiNext_iff) clNs _ anW ab d
/-- The StopIteration goes on. -/
theorem aiNext_wrong1 : ¬Obeys AiNextAt (fun a => do call "next" [← readP a "iterator"]) := aiNext_wrong (by decide +kernel)
theorem aiNext_wrong2 : ¬Obeys AiNextAt (fun a => quiet (do call "next" [← readP a "iterator"])) := aiNext_wrong (by decide +kernel)
theorem aiNext_wrong3 : ¬Obeys AiNextAt (fun a => do call "next" [← readP a "iterator", .none]) := aiNext_wrong (by decide +kernel)

/-! ### What the entries say -/
def MagicSidesHere : Prop := (GetMethodL getMethodA ∧ TheMethodL theMethodA) ∧
  (SideL "_get_eq" "__eq__" (getSide "_get_eq" "__eq__") ∧ OnePairL EqInnerAt eqA) ∧ (SideL "_get_ne" "__ne__" (getSide "_get_ne" "__ne__") ∧ OnePairL NeInnerAt neA) ∧
  (SideL "_get_iter" "__iter__" (getSide "_get_iter" "__iter__") ∧ Obeys IterInnerAt iterInner) ∧ (SideL "_get_async_iter" "__aiter__" (getSide "_get_async_iter" "__aiter__") ∧ Obeys AiterInnerAt aiterInner) ∧ SetMagicsL setMagicsA
theorem magicSidesHere : MagicSidesHere := ⟨⟨getMethod_law, theMethod_law⟩, ⟨side_law, eq_law⟩, ⟨side_law, ne_law⟩, ⟨side_law, iter_law⟩, ⟨side_law, aiter_law⟩, setMagics_law⟩
def MagicMocksHere : Prop := MxInitL mxInitA ∧ MxSpecL mxSpecA ∧ MxResetL mxResetA ∧ PxInitL pxInitA ∧ Obeys PxMakeAt pxMake ∧ GetL PxGetAt pxGetA
theorem magicMocksHere : MagicMocksHere := ⟨mxInit_law, mxSpec_law, mxReset_law, pxInit_law, pxMake_law, pxGet_law⟩
def PropertyHere : Prop := PrChildL prChildA ∧ GetL PrGetAt prGetA ∧ PrSetL prSetA ∧ AiInitL aiInitA ∧ Obeys AiNextAt aiNext
theorem propertyHere : PropertyHere := ⟨prChild_law, prGet_law, prSet_law, aiInit_law, aiNext_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
