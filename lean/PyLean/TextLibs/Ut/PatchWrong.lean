import PyLean.TextLibs.Ut.NcWrong
import PyLean.TextLibs.Ut.PatchEnter

/-! The laws of Ut/Patch.lean and Ut/PatchEnter.lean (_patch and patch of Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- m, which takes v for the answer of the calls f: they are made, but not looked at. -/
def faked (f : Call → Bool) (v : A) (m : M V) : M V := fun w s => m { w with run := fun c s => if f c then (v, s.attrs) else w.run c s } s
def isFn (n : String) (c : Call) : Bool := decide (c.fn = cs n)
def isAttr (n : String) (c : Call) : Bool := decide (c.fn = cs "getattr") && decide (c.args.drop 1 = [st n])
/-- `x.n = v` puts another thing there. -/
def setAs (n : String) (v : V) (m : M V) : M V := reArg "setattr" (fun l => match l with | [o, k, x] => if k = st n then [o, k, v] else [o, k, x] | l => l) m
def paStopIter : X := builtinX "StopIteration" []

/-! ### __init__, copy, __call__, the decorators -/
abbrev PaArgs := V × PatchArgs × Option V
def PaInitL (p : PaArgs → M V) : Prop := Obeys (fun a => PaInitAt a.1 a.2.1 a.2.2) p
def paInitA (a : PaArgs) : M V := paInit a.1 a.2.1 a.2.2
theorem paInit_law : PaInitL paInitA := obeys fun _ _ _ _ => paInit_iff
def pa0 : PatchArgs := ⟨.obj 2, st "a", cls "DEFAULT", .none, .bool false, .obj 3, .none, .none, dictV []⟩
theorem paInit_wrong {p} (a : PatchArgs) (w) (d : look clNs (p (me1, a, none) w ab) ≠ look clNs (paInitA (me1, a, none) w ab)) : ¬PaInitL p := not_obeys (f := paInitA) (fun _ _ _ _ => paInit_iff) clNs _ w ab d
def piW (b : A) : World := ckW [] [] [("_is_instance_mock", b), ("repr", .ok (st "r"))]
/-- unsafe=True is the default: `autospect=True` is let pass. -/
theorem paInit_wrong1 : ¬PaInitL (fun a => paInitA (a.1, a.2.1, some (dflt a.2.2 (.bool true)))) := paInit_wrong pa0 (piW no) (by decide +kernel)
/-- new and new_callable are both taken. -/
theorem paInit_wrong2 : ¬PaInitL (fun a => paTypos a.1 a.2.1 a.2.2) := paInit_wrong { pa0 with new := .int 1, callable := .obj 4 } (piW no) (by decide +kernel)
/-- autospec is looked at first. -/
theorem paInit_wrong3 : ¬PaInitL (fun a => if a.2.1.callable ≠ .none ∧ a.2.1.auto ≠ .none then raise (valueX (cs "Cannot use 'autospec' and 'new_callable' together")) else paInitA a) := paInit_wrong { pa0 with new := .int 1, callable := .obj 4, auto := .bool true } (piW no) (by decide +kernel)
/-- A mock as spec_set is let pass. -/
theorem paInit_wrong4 : ¬PaInitL (fun a => faked (isFn "_is_instance_mock") no (paInitA a)) := paInit_wrong pa0 (piW yes) (by decide +kernel)
/-- One list of additional patchers for all -/
theorem paInit_wrong5 : ¬PaInitL (fun a => setAs "additional_patchers" (.dict (V.list [.int 0, .int 0, .nil])) (paInitA a)) := paInit_wrong pa0 (piW no) (by decide +kernel)
def PaCopyL (p : V → M V) : Prop := Obeys PaCopyAt p
theorem paCopy_law : PaCopyL paCopy := obeys fun _ _ _ _ => paCopy_iff
def pcW : World := ckW [("getter", o 11), ("attribute", o 12), ("new", o 13), ("spec", o 14), ("create", o 15), ("spec_set", o 16), ("autospec", o 17), ("new_callable", o 18), ("kwargs", o 19), ("attribute_name", o 20), ("additional_patchers", .ok (V.list [.obj 21])), ("copy", o 22)] [(.obj 22, o 23)] [("_patch", o 24)]
theorem paCopy_wrong {p} (d : look clNs (p me1 pcW ab) ≠ look clNs (paCopy me1 pcW ab)) : ¬PaCopyL p := not_obeys (At := PaCopyAt) (fun _ _ _ _ => paCopy_iff) clNs _ pcW ab d
/-- The keyword arguments are dropped. -/
theorem paCopy_wrong1 : ¬PaCopyL (fun a => reArg "_patch" (fun l => l.take 8 ++ [dictV []]) (paCopy a)) := paCopy_wrong (by decide +kernel)
/-- The additional patchers are shared with the copy. -/
theorem paCopy_wrong2 : ¬PaCopyL (fun a => setAs "additional_patchers" (V.list [.obj 21]) (without "()" (paCopy a))) := paCopy_wrong (by decide +kernel)
/-- attribute_name is lost: the new mock is given by place. -/
theorem paCopy_wrong3 : ¬PaCopyL (fun a => setAs "attribute_name" .none (paCopy a)) := paCopy_wrong (by decide +kernel)
theorem paCopy_wrong4 : ¬PaCopyL (fun a => do let _ ← paCopy a; return a) := paCopy_wrong (by decide +kernel)
/-- unsafe=True goes on to the copy, which CPython does not do. -/
theorem paCopy_wrong5 : ¬PaCopyL (fun a => altered (renamed "_patch" fun c => { c with kw := [(cs "unsafe", .bool true)] }) (paCopy a)) := paCopy_wrong (by decide +kernel)
def PaClassL (p : Kinds × V × V × V → M V) : Prop := Obeys (fun a => PaClassAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
def paClassA (a : Kinds × V × V × V) : M V := paClass a.1 a.2.1 a.2.2.1 a.2.2.2
theorem paClass_law : PaClassL paClassA := obeys fun _ _ _ _ => paClass_iff
def pkW (n : String) (has : A) (pre : V := st "te") : World := ckW [("TEST_PREFIX", .ok pre), ("test_a", o 5), ("a", o 5), ("__call__", has), ("copy", o 7)] [(.obj 7, o 8), (.obj 8, o 9)] [("dir", .ok (listV [st n]))]
theorem paClass_wrong {p} (n : String) (has : A) (pre : V := st "te") (d : look clNs (p (kd, me1, .obj 2, .obj 3) (pkW n has pre) ab) ≠ look clNs (paClassA (kd, me1, .obj 2, .obj 3) (pkW n has pre) ab)) : ¬PaClassL p := not_obeys (f := paClassA) (fun _ _ _ _ => paClass_iff) clNs _ _ ab d
/-- Each attribute is wrapped, whatever its name. -/
theorem paClass_wrong1 : ¬PaClassL (fun a => faked (isAttr "TEST_PREFIX") (.ok (st "")) (paClassA a)) := paClass_wrong "a" (o 6) (d := by decide +kernel)
/-- One patcher for all methods -/
theorem paClass_wrong2 : ¬PaClassL (fun a => reArg "()" (fun l => match l with | [.obj 8, x] => [a.2.1, x] | l => l) (paClassA a)) := paClass_wrong "test_a" (o 6) (d := by decide +kernel)
/-- An attribute that cannot be called is wrapped too. -/
theorem paClass_wrong3 : ¬PaClassL (fun a => faked (isAttr "__call__") ok (paClassA a)) := paClass_wrong "test_a" (.error AE) (d := by decide +kernel)
theorem paClass_wrong4 : ¬PaClassL (fun a => lost (paClassA a)) := paClass_wrong "a" (o 6) (d := by decide +kernel)
/-- Bytes as TEST_PREFIX begin no name: no TypeError. -/
theorem paClass_wrong5 : ¬PaClassL (fun a => quiet (paClassA a) "TypeError") := paClass_wrong "test_a" (o 6) (rawV "bytes" (cs "te")) (by decide +kernel)
/-- Bytes are called a tuple in the message. -/
theorem paClass_wrong6 : ¬PaClassL (fun a => retold (fun _ => cs "startswith first arg must be str or a tuple of str, not tuple") (paClassA a)) := paClass_wrong "test_a" (o 6) (rawV "bytes" (cs "te")) (by decide +kernel)
/-- An instance of a subclass of str is no text. -/
theorem paClass_wrong7 : ¬PaClassL (fun a => paClassA ({ a.1 with base := fun _ => none }, a.2)) := paClass_wrong "test_a" (o 6) (.obj 77) (by decide +kernel)
def PaWrapL (n : String) (p : V × V → M V) : Prop := Obeys (fun a => PaDecorateAt n a.1 a.2) p
def paWrapA (n : String) (a : V × V) : M V := paDecorate n a.1 a.2
theorem paWrap_law {n} : PaWrapL n (paWrapA n) := obeys fun _ _ _ _ => paDecorate_iff
def syncP : String := "_patch.decorate_callable.<locals>.patched"
def asyncP : String := "_patch.decorate_async_callable.<locals>.patched"
def pwW (l : A) : World := ckW [("patchings", l), ("append", o 9)] [(.obj 5, o 6)] [("wraps", o 5)]
theorem paWrap_wrong {p} (n : String) (l : A) (d : look clNs (p (me1, .obj 2) (pwW l) ab) ≠ look clNs (paWrapA n (me1, .obj 2) (pwW l) ab)) : ¬PaWrapL n p := not_obeys (f := paWrapA n) (fun _ _ _ _ => paDecorate_iff) clNs _ _ ab d
/-- A function that is patched already is wrapped once more: the order of the arguments is another one. -/
theorem paWrap_wrong1 : ¬PaWrapL syncP (fun a => faked (isAttr "patchings") (.error AE) (paWrapA syncP a)) := paWrap_wrong _ (o 7) (by decide +kernel)
theorem paWrapAsync_wrong1 : ¬PaWrapL asyncP (fun a => faked (isAttr "patchings") (.error AE) (paWrapA asyncP a)) := paWrap_wrong _ (o 7) (by decide +kernel)
/-- One function for both kinds: the patch is undone before the coroutine runs. -/
theorem paWrapAsync_wrong2 : ¬PaWrapL asyncP (paWrapA syncP) := paWrap_wrong _ (.error AE) (by decide +kernel)
theorem paWrap_wrong2 : ¬PaWrapL syncP (paWrapA asyncP) := paWrap_wrong _ (.error AE) (by decide +kernel)
/-- The patch is not in the list of the new function. -/
theorem paWrap_wrong3 : ¬PaWrapL syncP (fun a => without "setattr" (paWrapA syncP a)) := paWrap_wrong _ (.error AE) (by decide +kernel)
theorem paWrapAsync_wrong3 : ¬PaWrapL asyncP (fun a => without "setattr" (paWrapA asyncP a)) := paWrap_wrong _ (.error AE) (by decide +kernel)
/-- The function itself is the answer. -/
theorem paWrap_wrong4 : ¬PaWrapL syncP (fun a => do let _ ← paWrapA syncP a; return a.2) := paWrap_wrong _ (.error AE) (by decide +kernel)
theorem paWrapAsync_wrong4 : ¬PaWrapL asyncP (fun a => do let _ ← paWrapA asyncP a; return a.2) := paWrap_wrong _ (.error AE) (by decide +kernel)

/-! ### decoration_helper, and the functions that it serves -/
abbrev DecoArgs := V × List V × Names × (List V → Names → M V)
/-- For each q, which says when the exception of `__exit__` is the one that it was told of, or a RuntimeError with it as its cause -/
def HelperL (p : (S → Bool) → DecoArgs → M V) : Prop := ∀ q, Obeys (fun a => HelperAt q a.1 a.2.1 a.2.2.1 fun x k w s r => r = a.2.2.2 x k w s) (p q)
def helperA (q : S → Bool) (a : DecoArgs) : M V := helperRun q a.1 a.2.1 a.2.2.1 a.2.2.2
theorem helper_law : HelperL helperA := fun _ => obeys fun _ _ _ _ => helper_iff fun _ _ _ _ _ => Iff.rfl
/-- One patch, 3: name is its attribute_name, new its new, a what its `__enter__` gives; ex is what `__exit__` of the stack 4 says, f the outcome of the function 2 -/
def heW (name new a ex f : A) : World := ckW [("patchings", .ok (V.list [.obj 3])), ("enter_context", o 6), ("attribute_name", name), ("new", new)] [(.obj 6, a), (.obj 2, f)] [("contextlib.ExitStack", o 4), ("__enter__", o 5), ("__exit__", ex), ("await", f)]
def heA : DecoArgs := (me1, [.int 1], [(cs "k", .int 2)], fun a k => callV (.obj 2) a k)
theorem helper_wrong {p} (w) (q : S → Bool := fun _ => false) (d : look clNs (p q heA w ab) ≠ look clNs (helperA q heA w ab)) : ¬HelperL p := fun L => not_obeys (f := helperA q) (fun _ _ _ _ => helper_iff fun _ _ _ _ _ => Iff.rfl) clNs _ w ab d (L q)
/-- The new mocks stand before the arguments of the call. -/
theorem helper_wrong1 : ¬HelperL (fun q a => helperRun q a.1 [] a.2.2.1 fun x k => a.2.2.2 (x ++ a.2.1) k) := helper_wrong (heW ok dfl (o 7) no (o 8)) (d := by decide +kernel)
/-- A mock that the caller has given as new is an argument too. -/
theorem helper_wrong2 : ¬HelperL (fun q a => faked (isAttr "new") dfl (helperA q a)) := helper_wrong (heW ok (o 9) (o 7) no (o 8)) (d := by decide +kernel)
/-- The names of patch.multiple are not looked at. -/
theorem helper_wrong3 : ¬HelperL (fun q a => faked (isAttr "attribute_name") ok (helperA q a)) := helper_wrong (heW (.ok (st "a")) dfl (.ok (dictV [(cs "a", .int 5)])) no (o 8)) (d := by decide +kernel)
/-- An exception in the function: the patches stay. -/
theorem helper_wrong4 : ¬HelperL (fun q a w s => match helperA q a w s with | (.error e, s) => (.error e, { s with log := s.log.filter fun c => c.fn ≠ cs "__exit__" }) | r => r) := helper_wrong (heW ok dfl (o 7) no (.error AE)) (d := by decide +kernel)
/-- An exception that an `__exit__` lets pass is raised all the same. -/
theorem helper_wrong5 : ¬HelperL (fun q a => faked (isFn "__exit__") no (helperA q a)) := helper_wrong (heW ok dfl (o 7) yes (.error AE)) (d := by decide +kernel)
/-- A StopIteration of the function comes out as a RuntimeError. -/
theorem helper_wrong6 : ¬HelperL (fun q a => noStopM (helperA q a)) := helper_wrong (heW ok dfl (o 7) no (.error paStopIter)) (d := by decide +kernel)
/-- A StopIteration of an `__enter__` comes out as it is. -/
theorem helper_wrong7 : ¬HelperL (fun q a w s => match helperA q a w s with | (.error e, s) => (.error (if e = stopX then paStopIter else e), s) | r => r) := helper_wrong (heW ok dfl (.error paStopIter) no ok) (d := by decide +kernel)
/-- The StopIteration of the function that `__exit__` raises again comes out as a RuntimeError. -/
theorem helper_wrong8 : ¬HelperL (fun _ a => helperA (fun _ => false) a) := helper_wrong (heW ok dfl (o 7) (.error paStopIter) (.error paStopIter)) (fun _ => true) (by decide +kernel)
/-- Another StopIteration of `__exit__`, which looks like that of the function, is taken for it. -/
theorem helper_wrong9 : ¬HelperL (fun _ a => helperA (fun _ => true) a) := helper_wrong (heW ok dfl (o 7) (.error paStopIter) (.error paStopIter)) (d := by decide +kernel)
abbrev RunArgs := (V × V) × List V × Names
def PaInnerL (p : (S → Bool) → RunArgs → M V) : Prop := ∀ q, Obeys (fun a => PaInnerAt q a.1.1 a.1.2 a.2.1 a.2.2) (p q)
def paInnerR (q : S → Bool) (a : RunArgs) : M V := paInner q a.1.1 a.1.2 a.2.1 a.2.2
theorem paInner_law : PaInnerL paInnerR := fun _ => obeys fun _ _ _ _ => paInner_iff
def ruA : RunArgs := ((me1, .obj 2), [.int 1], [(cs "k", .int 2)])
theorem paInner_wrong {p} (w) (q : S → Bool := fun _ => false) (d : look clNs (p q ruA w ab) ≠ look clNs (paInnerR q ruA w ab)) : ¬PaInnerL p := fun L => not_obeys (f := paInnerR q) (fun _ _ _ _ => paInner_iff) clNs _ w ab d (L q)
theorem paInner_wrong1 : ¬PaInnerL (fun q a => paInnerR q (a.1, a.2.1, [])) := paInner_wrong (heW ok dfl (o 7) no (o 8)) (d := by decide +kernel)
theorem paInner_wrong2 : ¬PaInnerL (fun q a => lost (paInnerR q a)) := paInner_wrong (heW ok dfl (o 7) no (o 8)) (d := by decide +kernel)
theorem paInner_wrong3 : ¬PaInnerL (fun q a => quiet (paInnerR q a)) := paInner_wrong (heW ok dfl (o 7) no (.error AE)) (d := by decide +kernel)
theorem paInner_wrong4 : ¬PaInnerL (fun _ a => paInnerR (fun _ => false) a) := paInner_wrong (heW ok dfl (o 7) (.error paStopIter) (.error paStopIter)) (fun _ => true) (by decide +kernel)
theorem paInner_wrong5 : ¬PaInnerL (fun _ a => paInnerR (fun _ => true) a) := paInner_wrong (heW ok dfl (o 7) (.error paStopIter) (.error paStopIter)) (d := by decide +kernel)
def PaInnerAL (p : (S → Bool) → RunArgs → M V) : Prop := ∀ q, Obeys (fun a => PaInnerAAt q a.1.1 a.1.2 a.2.1 a.2.2) (p q)
def paInnerAR (q : S → Bool) (a : RunArgs) : M V := paInnerA q a.1.1 a.1.2 a.2.1 a.2.2
theorem paInnerA_law : PaInnerAL paInnerAR := fun _ => obeys fun _ _ _ _ => paInnerA_iff
theorem paInnerA_wrong {p} (w) (q : S → Bool := fun _ => false) (d : look clNs (p q ruA w ab) ≠ look clNs (paInnerAR q ruA w ab)) : ¬PaInnerAL p := fun L => not_obeys (f := paInnerAR q) (fun _ _ _ _ => paInnerA_iff) clNs _ w ab d (L q)
/-- The coroutine is given back: the patch is undone when it runs. -/
theorem paInnerA_wrong1 : ¬PaInnerAL paInnerR := paInnerA_wrong (heW ok dfl (o 7) no (o 8)) (d := by decide +kernel)
theorem paInnerA_wrong2 : ¬PaInnerAL (fun q a => paInnerAR q (a.1, a.2.1, [])) := paInnerA_wrong (heW ok dfl (o 7) no (o 8)) (d := by decide +kernel)
/-- A StopIteration comes out of the coroutine as it is. -/
theorem paInnerA_wrong3 : ¬PaInnerAL (fun q a => helperRun q a.1.1 a.2.1 a.2.2 fun x k => do awaitM (← callV a.1.2 x k)) := paInnerA_wrong (heW ok dfl (o 7) no (.error paStopIter)) (d := by decide +kernel)
theorem paInnerA_wrong4 : ¬PaInnerAL (fun _ a => paInnerAR (fun _ => false) a) := paInnerA_wrong (heW ok dfl (o 7) (.error paStopIter) (.error paStopIter)) (fun _ => true) (by decide +kernel)
theorem paInnerA_wrong5 : ¬PaInnerAL (fun _ a => paInnerAR (fun _ => true) a) := paInnerA_wrong (heW ok dfl (o 7) (.error paStopIter) (.error paStopIter)) (d := by decide +kernel)

/-! ### _get_target, _patch_object, patch, _patch_multiple -/
def GetTargetL (p : V → M V) : Prop := Obeys GetTargetAt p
theorem getTarget_law : GetTargetL getTarget := obeys fun _ _ _ _ => getTarget_iff
def gtW : World := ckW [("rsplit", o 5)] [(.obj 5, .error AE)] [("partial", o 6), ("repr", .ok (st "r"))]
theorem getTarget_wrong {p} (t : V) (d : look clNs (p t gtW ab) ≠ look clNs (getTarget t gtW ab)) : ¬GetTargetL p := not_obeys (At := GetTargetAt) (fun _ _ _ _ => getTarget_iff) clNs _ gtW ab d
/-- At the first dot, not at the last -/
theorem getTarget_wrong1 : ¬GetTargetL (fun t => match t with | .str u => (match splitC 46 u with | a :: b :: l => targetEnd (.str a) (.str (joinC 46 (b :: l))) | _ => badTarget t) | t => getTarget t) := getTarget_wrong (st "a.b.c") (by decide +kernel)
/-- A name without a dot is an attribute of nothing. -/
theorem getTarget_wrong2 : ¬GetTargetL (fun t => match t with | .str u => if 46 ∈ u then getTarget t else targetEnd (st "") t | t => getTarget t) := getTarget_wrong (st "a") (by decide +kernel)
/-- The text without quotes -/
theorem getTarget_wrong3 : ¬GetTargetL (fun t => match t with | .str u => if 46 ∈ u then getTarget t else raise (targetX u) | t => getTarget t) := getTarget_wrong (st "a") (by decide +kernel)
/-- The AttributeError of an object that is no text comes out. -/
theorem getTarget_wrong4 : ¬GetTargetL (fun t => match t with | .str _ => getTarget t | t => do let r ← unpackTwo (← meth t "rsplit" [st ".", .int 1]); targetEnd r.1 r.2) := getTarget_wrong (.int 5) (by decide +kernel)
abbrev ObjArgs := V × V × PatchOpts
def PatchObjectL (p : ObjArgs → M V) : Prop := Obeys (fun a => PatchObjectAt a.1 a.2.1 a.2.2) p
def patchObjectA (a : ObjArgs) : M V := patchObject a.1 a.2.1 a.2.2
theorem patchObject_law : PatchObjectL patchObjectA := obeys fun _ _ _ _ => patchObject_iff
def poW : World := ckW [("additional_patchers", o 7), ("append", o 8)] [] [("_patch", o 5), ("_get_target", .ok (V.list [.obj 3, st "a"])), ("partial", o 6)]
theorem patchObject_wrong {p} (t : V) (k : PatchOpts) (d : look clNs (p (t, st "a", k) poW ab) ≠ look clNs (patchObjectA (t, st "a", k) poW ab)) : ¬PatchObjectL p := not_obeys (f := patchObjectA) (fun _ _ _ _ => patchObject_iff) clNs _ poW ab d
/-- A text is taken as the object. -/
theorem patchObject_wrong1 : ¬PatchObjectL (fun a => patchWith (V.list [cls "_patch_object.<locals>.<lambda>", a.1]) a.2.1 a.2.2) := patchObject_wrong (st "m.C") {} (by decide +kernel)
/-- create=True is the default: a name that is misspelt is made. -/
theorem patchObject_wrong2 : ¬PatchObjectL (fun a => patchObjectA (a.1, a.2.1, { a.2.2 with create := some (dflt a.2.2.create (.bool true)) })) := patchObject_wrong (.obj 2) {} (by decide +kernel)
theorem patchObject_wrong3 : ¬PatchObjectL (fun a => patchObjectA (a.1, a.2.1, { a.2.2 with unsafe_ := none })) := patchObject_wrong (.obj 2) { unsafe_ := some (.bool true) } (by decide +kernel)
theorem patchObject_wrong4 : ¬PatchObjectL (fun a => patchObjectA (a.1, a.2.1, { a.2.2 with kw := [] })) := patchObject_wrong (.obj 2) { kw := [(cs "k", .int 1)] } (by decide +kernel)
/-- What a call of the getter gives: the target itself, and nothing is asked. n is the place of the lambda. -/
def GetterL (n : String) (p : V → M V) : Prop := ∀ t w s, p (.cons (.meth (cs n)) (.cons t .nil)) w s = (.ok t, s)
theorem getter_law {n} : GetterL n getterRun := fun _ _ _ => rfl
def objLam : String := "_patch_object.<locals>.<lambda>"
def multiLam : String := "_patch_multiple.<locals>.<lambda>"
theorem getter_wrong {p n} (d : look clNs (p (V.list [cls n, .obj 2]) w0 ab) ≠ look clNs ((return .obj 2 : M V) w0 ab)) : ¬GetterL n p := fun L => d (by rw [show p (V.list [cls n, .obj 2]) w0 ab = _ from L (.obj 2) w0 ab]; rfl)
/-- `lambda: type(target)` -/
theorem getter_wrong1 : ¬GetterL objLam (fun g => do call "type" [← getterRun g]) := getter_wrong (by decide +kernel)
theorem multiGetter_wrong1 : ¬GetterL multiLam (fun g => do call "type" [← getterRun g]) := getter_wrong (by decide +kernel)
/-- `lambda: None` -/
theorem getter_wrong2 : ¬GetterL objLam (fun _ => return .none) := getter_wrong (by decide +kernel)
theorem multiGetter_wrong2 : ¬GetterL multiLam (fun _ => return .none) := getter_wrong (by decide +kernel)
/-- The target is copied. -/
theorem getter_wrong3 : ¬GetterL objLam (fun g => do call "copy.copy" [← getterRun g]) := getter_wrong (by decide +kernel)
theorem multiGetter_wrong3 : ¬GetterL multiLam (fun g => do call "copy.copy" [← getterRun g]) := getter_wrong (by decide +kernel)
abbrev NameArgs := V × PatchOpts
def PatchUL (p : NameArgs → M V) : Prop := Obeys (fun a => PatchUAt a.1 a.2) p
def patchUA (a : NameArgs) : M V := patchU a.1 a.2
theorem patchU_law : PatchUL patchUA := obeys fun _ _ _ _ => patchU_iff
theorem patchU_wrong {p} (k : PatchOpts) (d : look clNs (p (st "m.a", k) poW ab) ≠ look clNs (patchUA (st "m.a", k) poW ab)) : ¬PatchUL p := not_obeys (f := patchUA) (fun _ _ _ _ => patchU_iff) clNs _ poW ab d
/-- new=None is the default: no mock is made. -/
theorem patchU_wrong1 : ¬PatchUL (fun a => patchUA (a.1, { a.2 with new := some (dflt a.2.new .none) })) := patchU_wrong {} (by decide +kernel)
/-- spec and spec_set are exchanged. -/
theorem patchU_wrong2 : ¬PatchUL (fun a => patchUA (a.1, { a.2 with spec := a.2.specSet, specSet := a.2.spec })) := patchU_wrong { spec := some (.bool true) } (by decide +kernel)
theorem patchU_wrong3 : ¬PatchUL (fun a => patchUA (a.1, { a.2 with unsafe_ := none })) := patchU_wrong { unsafe_ := some (.bool true) } (by decide +kernel)
theorem patchU_wrong4 : ¬PatchUL (fun a => patchUA (a.1, { a.2 with kw := [] })) := patchU_wrong { kw := [(cs "k", .int 1)] } (by decide +kernel)
def PatchMultipleL (p : NameArgs → M V) : Prop := Obeys (fun a => PatchMultipleAt a.1 a.2) p
def patchMultipleA (a : NameArgs) : M V := patchMultiple a.1 a.2
theorem patchMultiple_law : PatchMultipleL patchMultipleA := obeys fun _ _ _ _ => patchMultiple_iff
def twoKw : PatchOpts := { kw := [(cs "a", .int 1), (cs "b", .int 2)] }
theorem patchMultiple_wrong {p} (t : V) (k : PatchOpts) (d : look clNs (p (t, k) poW ab) ≠ look clNs (patchMultipleA (t, k) poW ab)) : ¬PatchMultipleL p := not_obeys (f := patchMultipleA) (fun _ _ _ _ => patchMultiple_iff) clNs _ poW ab d
/-- No name is no error. -/
theorem patchMultiple_wrong1 : ¬PatchMultipleL (fun a => if a.2.kw = [] then return .none else patchMultipleA a) := patchMultiple_wrong (.obj 2) {} (by decide +kernel)
/-- Only the first name is patched. -/
theorem patchMultiple_wrong2 : ¬PatchMultipleL (fun a => patchMultipleA (a.1, { a.2 with kw := a.2.kw.take 1 })) := patchMultiple_wrong (.obj 2) twoKw (by decide +kernel)
/-- The patches do not know their names: the mocks are given by place. -/
theorem patchMultiple_wrong3 : ¬PatchMultipleL (fun a => without "setattr" (patchMultipleA a)) := patchMultiple_wrong (.obj 2) twoKw (by decide +kernel)
/-- A text is the object itself. -/
theorem patchMultiple_wrong4 : ¬PatchMultipleL (fun a => multiWith (V.list [cls "_patch_multiple.<locals>.<lambda>", a.1]) a.2) := patchMultiple_wrong (st "m") twoKw (by decide +kernel)
/-- create is dropped. -/
theorem patchMultiple_wrong5 : ¬PatchMultipleL (fun a => patchMultipleA (a.1, { a.2 with create := none })) := patchMultiple_wrong (.obj 2) { twoKw with create := some (.bool true) } (by decide +kernel)

/-! ### get_original, start, stop -/
/-- p gives and does what the law says for each `target.__dict__` that is a dict or an object, and for one that is not there. -/
def GetOriginalL (p : Kinds × V × V → M V) : Prop := ∀ a w s, OwnDict a.2.1 w s → GetOriginalAt a.1 a.2.1 a.2.2 w s (p a w s)
def getOriginalA (a : Kinds × V × V) : M V := getOriginal a.1 a.2.1 a.2.2
theorem getOriginal_law : GetOriginalL getOriginalA := fun _ _ _ _ => getOriginal_iff.2 rfl
/-- item: `target.__dict__["a"]`; at: `target.a`; b: is the name in _builtins, and the target a module? -/
def goW (item at_ b : A) (name : V := st "a") (dict : V := .obj 6) : World := ckW [("getter", o 5), ("attribute", .ok name), ("__dict__", .ok dict), ("a", at_), ("create", no)] [(.obj 5, o 7)] [("[]", item), ("in", b), ("isinstance", b), ("str", .ok (st "t"))]
def KeyE : X := builtinX "KeyError" ["LookupError"]
/-- The hypothesis of the law holds in the world w. -/
def ownHere (o : V) (w : World) (s : S) : Bool := match (do let t ← meth o "getter"; let _ ← readP o "attribute"; readP t "__dict__" : M V) w s with | (.ok d, _) => ownKind d | _ => true
theorem ownHere_of {o w s} (h : ownHere o w s = true) : OwnDict o w s := fun d s' e => by unfold ownHere at h; rw [e] at h; exact h
theorem getOriginal_not {p} (c) (w) (d : ownHere me1 w ab = true ∧ look clNs (p (c, me1, .obj 2) w ab) ≠ look clNs (getOriginalA (c, me1, .obj 2) w ab)) : ¬GetOriginalL p := fun L => off clNs (getOriginal_iff.1 (L _ _ _ (ownHere_of d.1))) d.2
theorem getOriginal_wrong {p} (w) (d : ownHere me1 w ab = true ∧ look clNs (p (kd, me1, .obj 2) w ab) ≠ look clNs (getOriginalA (kd, me1, .obj 2) w ab)) : ¬GetOriginalL p := getOriginal_not kd w d
/-- An inherited attribute is taken as one of the target: it is set, not deleted, at the end. -/
theorem getOriginal_wrong1 : ¬GetOriginalL (fun a w s => match getOriginalA a w s with | (.ok (.cons x _), s) => (.ok (V.list [x, .bool true]), s) | r => r) := getOriginal_wrong (goW (.error KeyE) (o 8) no) (by decide +kernel)
/-- A name that is not there is no error. -/
theorem getOriginal_wrong2 : ¬GetOriginalL (fun a => tryX (getOriginalA a) ["AttributeError"] fun _ => return V.list [defaultV, .bool false]) := getOriginal_wrong (goW (.error KeyE) (.error AE) no) (by decide +kernel)
/-- `open` of a module, which has none of its own, is an error. -/
theorem getOriginal_wrong3 : ¬GetOriginalL (fun a => faked (isFn "in") no (getOriginalA a)) := getOriginal_wrong (goW (.error KeyE) (.error AE) yes) (by decide +kernel)
/-- `getattr` only: a descriptor is asked for its value. -/
theorem getOriginal_wrong4 : ¬GetOriginalL (fun a => faked (isFn "[]") (.error KeyE) (getOriginalA a)) := getOriginal_wrong (goW (o 9) (o 8) no) (by decide +kernel)
/-- The __dict__ of an instance has not the name of a method: KeyError comes out. -/
theorem getOriginal_wrong5 : ¬GetOriginalL (fun a w s => let t := getOriginalA a w s; if (t.2.log.any fun c => decide (c.args = [.obj 7, st "a"])) = true then (.error KeyE, t.2) else t) := getOriginal_wrong (goW ok (o 8) no (dict := .dict (V.list [V.list [st "b", .int 1]]))) (by decide +kernel)
/-- What the dict has is taken for inherited. -/
theorem getOriginal_wrong6 : ¬GetOriginalL (fun a w s => match getOriginalA a w s with | (.ok (.cons x _), s) => (.ok (V.list [x, .bool false]), s) | r => r) := getOriginal_wrong (goW ok (o 8) no (dict := .dict (V.list [V.list [st "a", .int 1]]))) (by decide +kernel)
/-- Each name that is no text is called a list. -/
theorem getOriginal_wrong7 : ¬GetOriginalL (fun a => retold (fun _ => cs "attribute name must be string, not 'list'") (getOriginalA a)) := getOriginal_wrong (goW (.error KeyE) (o 8) no (name := rawV "bytes" (cs "m"))) (by decide +kernel)
/-- An instance of a subclass of str is no name. -/
theorem getOriginal_wrong8 : ¬GetOriginalL (fun a => getOriginalA ({ a.1 with base := fun _ => none }, a.2)) := getOriginal_wrong (goW (.error KeyE) (o 8) no (name := .obj 77)) (by decide +kernel)
/-- The name is an object that cannot be hashed, and __dict__ a dict. -/
def kh : Kinds := { name := fun _ => cs "set", noHash := (fun n => if n = 76 then some (typeX (cs "unhashable type: 'set'")) else none), full := fun _ => cs "m.set" }
def hashWorld : World := goW ok (o 8) no (name := .obj 76) (dict := .dict (V.list [V.list [st "a", .int 1]]))
/-- "attribute name must be string, not 'set'": the hash is not asked. -/
theorem getOriginal_wrong9 : ¬GetOriginalL (fun a => getOriginalA ({ a.1 with noHash := fun _ => none }, a.2)) := getOriginal_not kh hashWorld (by decide +kernel)
/-- The name of the type without its module -/
theorem getOriginal_wrong10 : ¬GetOriginalL (fun a => getOriginalA ({ a.1 with full := a.1.name }, a.2)) := getOriginal_not kh hashWorld (by decide +kernel)
/-- (True,) is not found under the key (1,): members of other types are not the same. -/
theorem getOriginal_wrong11 : ¬GetOriginalL (fun a => do match ← readP a.2.1 "attribute" with | .cons (.bool _) _ => raise (typeX (cs "attribute name must be string, not 'tuple'")) | _ => getOriginalA a) :=
  getOriginal_wrong (goW ok (o 8) no (name := V.list [.bool true]) (dict := .dict (V.list [V.list [V.list [.int 1], .int 5]]))) (by decide +kernel)
/-- The float 1.0 is not found under the key 1. -/
theorem getOriginal_wrong12 : ¬GetOriginalL (fun a => do if (fltOf (← readP a.2.1 "attribute")).isSome = true then raise (typeX (cs "attribute name must be string, not 'float'")) else getOriginalA a) :=
  getOriginal_wrong (goW ok (o 8) no (name := fltV (Binary64.F64.ofBits 4607182418800017408)) (dict := .dict (V.list [V.list [.int 1, .int 5]]))) (by decide +kernel)
/-- A target without a __dict__, as an instance of a class with __slots__, is an error. -/
theorem getOriginal_wrong13 : ¬GetOriginalL (fun a w s => let t := getOriginalA a w s; if (t.2.log.any fun c => decide (c.fn = cs "[]")) = true then t else (.error AE, t.2)) := getOriginal_wrong { goW ok (o 8) no with run := fun c s => if isAttr "__dict__" c = true then (.error AE, s.attrs) else (goW ok (o 8) no).run c s } (by decide +kernel)
/-- Another exception of `__dict__[name]` is taken for a name that is not there. -/
theorem getOriginal_wrong14 : ¬GetOriginalL (fun a => altered id (fun w s => getOriginalA a { w with run := fun c s => match w.run c s with | (.error e, t) => (.error (if c.fn = cs "[]" then KeyE else e), t) | r => r } s)) := getOriginal_wrong (goW (.error (builtinX "TypeError" [] (cs "x"))) (o 8) no) (by decide +kernel)
def PaStartL (p : V → M V) : Prop := Obeys PaStartAt p
theorem paStart_law : PaStartL paStart := obeys fun _ _ _ _ => paStart_iff
def ssW (r : A) : World := ckW [("__enter__", o 5), ("__exit__", o 6), ("_active_patches", o 7), ("append", o 8), ("remove", o 9)] [(.obj 5, o 10), (.obj 6, o 11), (.obj 9, r)]
theorem paStart_wrong {p} (d : look clNs (p me1 (ssW ok) ab) ≠ look clNs (paStart me1 (ssW ok) ab)) : ¬PaStartL p := not_obeys (At := PaStartAt) (fun _ _ _ _ => paStart_iff) clNs _ _ ab d
/-- stopall does not find the patch. -/
theorem paStart_wrong1 : ¬PaStartL (fun a => meth a "__enter__") := paStart_wrong (by decide +kernel)
/-- It is in the list even when `__enter__` fails. -/
theorem paStart_wrong2 : ¬PaStartL (fun a => do let _ ← meth (← readP a "_active_patches") "append" [a]; meth a "__enter__") := paStart_wrong (by decide +kernel)
theorem paStart_wrong3 : ¬PaStartL (fun a => lost (paStart a)) := paStart_wrong (by decide +kernel)
def PaStopL (p : V → M V) : Prop := Obeys PaStopAt p
theorem paStop_law : PaStopL paStop := obeys fun _ _ _ _ => paStop_iff
theorem paStop_wrong {p} (r : A) (d : look clNs (p me1 (ssW r) ab) ≠ look clNs (paStop me1 (ssW r) ab)) : ¬PaStopL p := not_obeys (At := PaStopAt) (fun _ _ _ _ => paStop_iff) clNs _ _ ab d
/-- A patch that was not started is an error. -/
theorem paStop_wrong1 : ¬PaStopL (fun a => do let _ ← meth (← readP a "_active_patches") "remove" [a]; meth a "__exit__" [.none, .none, .none]) := paStop_wrong (.error (valueX [])) (by decide +kernel)
/-- ... or its `__exit__` is called. -/
theorem paStop_wrong2 : ¬PaStopL (fun a => do let _ ← quiet (do meth (← readP a "_active_patches") "remove" [a]) "ValueError"; meth a "__exit__" [.none, .none, .none]) := paStop_wrong (.error (valueX [])) (by decide +kernel)
theorem paStop_wrong3 : ¬PaStopL (fun a => lost (paStop a)) := paStop_wrong ok (by decide +kernel)

/-! ### __exit__, __enter__ -/
def PeExitL (p : Kinds × V × List V → M V) : Prop := Obeys (fun a => PeExitAt a.1 a.2.1 a.2.2) p
def peExitA (a : Kinds × V × List V) : M V := peExit a.1 a.2.1 a.2.2
theorem peExit_law : PeExitL peExitA := obeys fun _ _ _ _ => peExit_iff
def peXW (started loc : A) (n : String) : World := ckW [("is_started", started), ("is_local", loc), ("temp_original", o 5), ("target", o 6), ("attribute", .ok (st n)), ("create", no), (n, o 7), ("_exit_stack", o 8), ("__exit__", o 9)] [(.obj 9, yes)]
theorem peExit_wrong {p} (w) (d : look clNs (p (kd, me1, [.none]) w ab) ≠ look clNs (peExitA (kd, me1, [.none]) w ab)) : ¬PeExitL p := not_obeys (f := peExitA) (fun _ _ _ _ => peExit_iff) clNs _ w ab d
/-- A second `__exit__` does the work again. -/
theorem peExit_wrong1 : ¬PeExitL (fun a => faked (isAttr "is_started") yes (peExitA a)) := peExit_wrong (peXW no yes "a") (by decide +kernel)
/-- An inherited attribute stays on the target. -/
theorem peExit_wrong2 : ¬PeExitL (fun a => faked (isAttr "is_local") yes (peExitA a)) := peExit_wrong (peXW yes no "a") (by decide +kernel)
/-- `__doc__`, which each class has, is not put back. -/
theorem peExit_wrong3 : ¬PeExitL (fun a => do let _ ← readP a.2.1 "is_started"; let _ ← readP a.2.1 "is_local"; let _ ← call "delattr" [← readP a.2.1 "target", ← readP a.2.1 "attribute"]; let _ ← readP a.2.1 "create"; let t ← readP a.2.1 "target"; let _ ← hasV a.1 t (← readP a.2.1 "attribute"); let _ ← readP a.2.1 "attribute"; peClose a.2.1 a.2.2) :=
  peExit_wrong (peXW yes no "__doc__") (by decide +kernel)
/-- The answer of the stack is lost: an exception that a patch lets pass comes out. -/
theorem peExit_wrong4 : ¬PeExitL (fun a => lost (peExitA a)) := peExit_wrong (peXW yes yes "a") (by decide +kernel)
/-- The stack is not told of the exception. -/
theorem peExit_wrong5 : ¬PeExitL (fun a => peExitA (a.1, a.2.1, [])) := peExit_wrong (peXW yes yes "a") (by decide +kernel)
/-- An attribute that reads as a text and then as bytes: each other object is called a list. -/
theorem peExit_wrong6 : ¬PeExitL (fun a => retold (fun _ => cs "attribute name must be string, not 'list'") (peExitA a)) :=
  peExit_wrong { peXW yes no "a" with run := fun c s => if c.args = [me1, st "attribute"] then (.ok (rawV "bytes" (cs "m")), s.attrs) else (peXW yes no "a").run c s } (by decide +kernel)
/-- hasattr is not asked: the proxies keep the mock. -/
theorem peExit_wrong7 : ¬PeExitL (fun a => faked (fun c => decide (c.args = [.obj 6, st "a"])) ok (peExitA a)) := peExit_wrong { peXW yes no "a" with run := fun c s => if c.args = [.obj 6, st "a"] ∧ c.fn = cs "getattr" then (.error AE, s.attrs) else (peXW yes no "a").run c s } (by decide +kernel)
def PeEnterL (p : V → M V) : Prop := Obeys PeEnterAt p
theorem peEnter_law : PeEnterL peEnter := obeys fun _ _ _ _ => peEnter_iff
/-- A patch of an attribute a with new=DEFAULT; the class of the mock gives mock, 20; `__exit__` says no. -/
def enW (r : List (String × A)) (l : List (String × A)) (mock : A := o 20) : World := ckW (r ++ [("is_started", no), ("new", dfl), ("spec", ok), ("spec_set", ok), ("autospec", ok), ("kwargs", .ok (dictV [(cs "k", .int 1)])), ("new_callable", ok), ("getter", o 5), ("get_original", o 6), ("target", o 7),
  ("attribute", .ok (st "a")), ("attribute_name", ok), ("__exit__", o 8), ("_exit_stack", o 9), ("enter_context", o 10), ("additional_patchers", .ok .nil)]) [(.obj 5, o 7), (.obj 6, .ok (V.list [.obj 11, .bool true])), (.obj 8, no), (.obj 12, mock)]
  (l ++ [("MagicMock", mock), ("NonCallableMagicMock", mock), ("AsyncMock", mock), ("create_autospec", mock), ("isinstance", no), ("issubclass", yes), ("_is_list", no), ("callable", yes), ("_is_async_obj", no), ("_is_instance_mock", no), ("contextlib.ExitStack", o 9), ("==", no)])
theorem peEnter_wrong {p} (w) (d : look clNs (p me1 w ab) ≠ look clNs (peEnter me1 w ab)) : ¬PeEnterL p := not_obeys (At := PeEnterAt) (fun _ _ _ _ => peEnter_iff) clNs _ w ab d
/-- A second start patches the patched attribute. -/
theorem peEnter_wrong1 : ¬PeEnterL (faked (isAttr "is_started") no ∘ peEnter) := peEnter_wrong (enW [("is_started", yes)] []) (by decide +kernel)
/-- autospec=False counts as given. -/
theorem peEnter_wrong2 : ¬PeEnterL (fun a => do if (← readP a "autospec") = .bool false then raise (typeX (cs "Can't specify spec and autospec")) else peEnter a) := peEnter_wrong (enW [("autospec", no), ("spec", yes)] []) (by decide +kernel)
/-- spec and autospec together are let pass: spec is not looked at. -/
theorem peEnter_wrong3 : ¬PeEnterL (faked (isAttr "spec") ok ∘ peEnter) := peEnter_wrong (enW [("autospec", yes), ("spec", yes)] []) (by decide +kernel)
/-- setattr fails: the patch stays started. -/
theorem peEnter_wrong4 : ¬PeEnterL (without "()" ∘ peEnter) := peEnter_wrong (enW [] [("setattr", .error AE)]) (by decide +kernel)
/-- A coroutine function gets a MagicMock. -/
theorem peEnter_wrong5 : ¬PeEnterL (faked (isFn "_is_async_obj") no ∘ peEnter) := peEnter_wrong (enW [] [("_is_async_obj", yes)]) (by decide +kernel)
/-- The keyword arguments beside a new that is given are lost without a word. -/
theorem peEnter_wrong6 : ¬PeEnterL (faked (isAttr "kwargs") (.ok (dictV [])) ∘ peEnter) := peEnter_wrong (enW [("new", o 13)] []) (by decide +kernel)
/-- The mock does not get the name of the attribute. -/
theorem peEnter_wrong7 : ¬PeEnterL (altered (renamed "MagicMock" fun c => { c with kw := c.kw.filter fun p => p.1 ≠ cs "name" }) ∘ peEnter) := peEnter_wrong (enW [] [("isinstance", yes)]) (by decide +kernel)
/-- With a class as spec the answer of a call has no spec: return_value is not set. -/
theorem peEnter_wrong8 : ¬PeEnterL (faked (isFn "_is_instance_mock") no ∘ peEnter) := peEnter_wrong (enW [("spec", yes), ("resolve", o 5)] [("isinstance", yes), ("_is_instance_mock", yes)]) (by decide +kernel)
/-- With attribute_name the mock itself is the answer, no dict. -/
theorem peEnter_wrong9 : ¬PeEnterL (faked (isAttr "attribute_name") ok ∘ peEnter) := peEnter_wrong (enW [("attribute_name", .ok (st "a"))] []) (by decide +kernel)
/-- spec_set=True beside autospec is dropped. -/
theorem peEnter_wrong10 : ¬PeEnterL (altered (renamed "create_autospec" fun c => { c with kw := c.kw.map fun p => if p.1 = cs "spec_set" then (p.1, .bool false) else p }) ∘ peEnter) := peEnter_wrong (enW [("autospec", yes), ("spec_set", yes)] []) (by decide +kernel)

/-! ### What the entries say -/
def PatchMakeHere : Prop := PaInitL paInitA ∧ PaCopyL paCopy ∧ GetTargetL getTarget ∧ (PatchObjectL patchObjectA ∧ GetterL objLam getterRun) ∧ PatchUL patchUA ∧ (PatchMultipleL patchMultipleA ∧ GetterL multiLam getterRun)
theorem patchMakeHere : PatchMakeHere := ⟨paInit_law, paCopy_law, getTarget_law, ⟨patchObject_law, getter_law⟩, patchU_law, ⟨patchMultiple_law, getter_law⟩⟩
def PatchWrapHere : Prop := PdCallL pdCallA ∧ PaClassL paClassA ∧ PaWrapL syncP (paWrapA syncP) ∧ PaInnerL paInnerR ∧ PaWrapL asyncP (paWrapA asyncP) ∧ PaInnerAL paInnerAR ∧ HelperL helperA
theorem patchWrapHere : PatchWrapHere := ⟨pdCall_law, paClass_law, paWrap_law, paInner_law, paWrap_law, paInnerA_law, helper_law⟩
def PatchRunHere : Prop := GetOriginalL getOriginalA ∧ PeEnterL peEnter ∧ PeExitL peExitA ∧ PaStartL paStart ∧ PaStopL paStop
theorem patchRunHere : PatchRunHere := ⟨getOriginal_law, peEnter_law, peExit_law, paStart_law, paStop_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
