import PyLean.TextLibs.Ut.ChecksWrong
import PyLean.TextLibs.Ut.Calls

/-! The laws of Ut/Calls.lean (Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def clNs : List String := ["self.obj"]
/-- The answer of a mock: another value -/
def swap (a b : V) (m : M V) : M V := do let r ← m; if r = a then return b else return r

/-! ### Constant bodies, _MockIter, __call__ and _mock_call -/
def PassL (p : FnArgs → M V) : Prop := ∀ a w s, p a w s = (.ok .none, s)
/-- Base.__init__ and CallableMixin._mock_check_sig -/
def plainInit : FnArgs → M V := passBody
def noCheckSig : FnArgs → M V := passBody
theorem pass_law : PassL passBody := fun _ _ _ => rfl
/-- The mock itself is given back. -/
theorem pass_wrong1 : ¬PassL (fun a => return a.1) := fun L => absurd (congrArg Prod.fst (L (me1, [], []) w0 ab)) (by simp only [pure_run]; intro h; cases h)
/-- Arguments are refused, as object.__init__ does. -/
theorem pass_wrong2 : ¬PassL (fun a => if a.2.1 = [] then return .none else raise noExcX) := fun L => absurd (congrArg Prod.fst (L (me1, [.none], []) w0 ab)) (by simp only [ite_run]; intro h; cases h)
/-- _safe_super(...).__init__ is asked. -/
theorem pass_wrong3 : ¬PassL (fun a => lost (call "_safe_super" [cls "Base", a.1])) := fun L => absurd (congrArg (fun r => r.2.log.length) (L (me1, [], []) w0 ab)) (by decide +kernel)
def MiInitL (p : V → M V) : Prop := Obeys MiInitAt p
theorem miInit_law : MiInitL miInit := obeys fun _ _ _ _ => miInit_iff
theorem miInit_wrong {p} (w) (d : look clNs (p me1 w ab) ≠ look clNs (miInit me1 w ab)) : ¬MiInitL p := not_obeys (f := miInit) (fun _ _ _ _ => miInit_iff) clNs _ w ab d
/-- The iterable itself is kept. -/
theorem miInit_wrong1 : ¬MiInitL (fun a => do let _ ← call "iter" [a]; set "self.obj" a; return .none) := miInit_wrong (tell [o 5]) (by decide +kernel)
theorem miInit_wrong2 : ¬MiInitL (fun a => do set "self.obj" a; return .none) := miInit_wrong (tell [o 5]) (by decide +kernel)
theorem miInit_wrong3 : ¬MiInitL (fun a => quiet (miInit a)) := miInit_wrong (tell [.error AE]) (by decide +kernel)
def MiNextL (p : T → M V) : Prop := Obeys MiNextAt p
theorem miNext_law : MiNextL miNext := obeys fun _ _ _ _ => miNext_iff
def objS : S := ab.put [(cs "self.obj", .obj 3)]
theorem miNext_wrong {p} (w) (d : look clNs (p (cs "_MockIter") w objS) ≠ look clNs (miNext (cs "_MockIter") w objS)) : ¬MiNextL p := not_obeys (f := miNext) (fun _ _ _ _ => miNext_iff) clNs _ w objS d
/-- The end of the iterator gives None. -/
theorem miNext_wrong1 : ¬MiNextL (fun a => quiet (miNext a) "StopIteration") := miNext_wrong (tell [.error (builtinX "StopIteration" [])]) (by decide +kernel)
theorem miNext_wrong2 : ¬MiNextL (fun a => lost (miNext a)) := miNext_wrong (tell [o 5]) (by decide +kernel)
/-- It begins again at each step. -/
theorem miNext_wrong3 : ¬MiNextL (fun c => do let i ← call "iter" [← sf c "obj"]; call "next" [i]) := miNext_wrong (tell [o 5]) (by decide +kernel)
def CallMockL (p : FnArgs → M V) : Prop := Obeys (fun a => CallMockAt a.1 a.2.1 a.2.2) p
def callMockA (a : FnArgs) : M V := callMock a.1 a.2.1 a.2.2
theorem callMock_law : CallMockL callMockA := obeys fun _ _ _ _ => callMock_iff
def cmW (a b : A) : World := ckW [("_mock_check_sig", o 5), ("_increment_mock_call", o 6), ("_mock_call", o 7), ("_execute_mock_call", o 8)] [(.obj 5, a), (.obj 7, b), (.obj 8, b)]
theorem callMock_wrong {p} (w) (d : look clNs (p passA w ab) ≠ look clNs (callMockA passA w ab)) : ¬CallMockL p := not_obeys (f := callMockA) (fun _ _ _ _ => callMock_iff) clNs _ w ab d
/-- A call that does not fit the signature is counted too. -/
theorem callMock_wrong1 : ¬CallMockL (fun a => do let _ ← methK a.1 "_increment_mock_call" a.2.1 a.2.2; let _ ← methK a.1 "_mock_check_sig" a.2.1 a.2.2; methK a.1 "_mock_call" a.2.1 a.2.2) := callMock_wrong (cmW (.error AE) ok) (by decide +kernel)
theorem callMock_wrong2 : ¬CallMockL (fun a => lost (callMockA a)) := callMock_wrong (cmW ok (o 9)) (by decide +kernel)
/-- The keyword arguments are dropped. -/
theorem callMock_wrong3 : ¬CallMockL (fun a => callMockA (a.1, a.2.1, [])) := callMock_wrong (cmW ok (o 9)) (by decide +kernel)
def MockCallL (p : FnArgs → M V) : Prop := Obeys (fun a w s y => MethK a.1 "_execute_mock_call" a.2.1 a.2.2 w s y fun v s => y = (.ok v, s)) p
def mockCallA (a : FnArgs) : M V := mockCall a.1 a.2.1 a.2.2
theorem mockCall_iff {a : FnArgs} {w s y} : (MethK a.1 "_execute_mock_call" a.2.1 a.2.2 w s y fun v s => y = (.ok v, s)) ↔ y = mockCallA a w s := passOn_iff
theorem mockCall_law : MockCallL mockCallA := obeys fun _ _ _ _ => mockCall_iff
theorem mockCall_wrong {p} (w) (d : look clNs (p passA w ab) ≠ look clNs (mockCallA passA w ab)) : ¬MockCallL p := not_obeys (f := mockCallA) (fun _ _ _ _ => mockCall_iff) clNs _ w ab d
theorem mockCall_wrong1 : ¬MockCallL (fun a => lost (mockCallA a)) := mockCall_wrong (cmW ok (o 9)) (by decide +kernel)
theorem mockCall_wrong2 : ¬MockCallL (fun a => mockCallA (a.1, a.2.1, [])) := mockCall_wrong (cmW ok (o 9)) (by decide +kernel)
theorem mockCall_wrong3 : ¬MockCallL (fun a => quiet (mockCallA a)) := mockCall_wrong (cmW ok (.error AE)) (by decide +kernel)

/-! ### _execute_mock_call -/
def ExecCallL (p : FnArgs → M V) : Prop := Obeys (fun a => ExecCallAt a.1 a.2.1 a.2.2) p
def execCallA (a : FnArgs) : M V := execCall a.1 a.2.1 a.2.2
theorem execCall_law : ExecCallL execCallA := obeys fun _ _ _ _ => execCall_iff
def dfl : A := .ok (cls "DEFAULT")
/-- e: side_effect; c: is it callable? r: what it gives; v: _mock_return_value; x: _mock_wraps -/
def efctW (e : A) (exc c r v x : A) : World := ckW [("side_effect", e), ("_mock_return_value", v), ("return_value", o 9), ("_mock_delegate", ok), ("_mock_wraps", x)] [(.obj 5, r), (.obj 6, o 11)] [("_is_exception", exc), ("_callable", c), ("next", r)]
theorem execCall_wrong {p} (w) (d : look clNs (p passA w ab) ≠ look clNs (execCallA passA w ab)) : ¬ExecCallL p := not_obeys (f := execCallA) (fun _ _ _ _ => execCall_iff) clNs _ w ab d
/-- A side effect that gives DEFAULT: DEFAULT is the answer. -/
theorem execCall_wrong1 : ¬ExecCallL (fun a => do if (← readP a.1 "side_effect") = .none then execCallA a else effectM a.1 a.2.1 a.2.2) := execCall_wrong (efctW (o 5) no yes dfl ok ok) (by decide +kernel)
/-- An exception as side effect is given back, not raised. -/
theorem execCall_wrong2 : ¬ExecCallL (fun a => do let e ← readP a.1 "side_effect"; if (← isA "_is_exception" [e]) = true then return e else execCallA a) := execCall_wrong (efctW (ax TE) yes no ok ok ok) (by decide +kernel)
/-- The side effect is called without the arguments. -/
theorem execCall_wrong3 : ¬ExecCallL (fun a => altered (renamed "()" fun c => { c with args := c.args.take 1, kw := [] }) (execCallA a)) := execCall_wrong (efctW (o 5) no yes (o 7) ok ok) (by decide +kernel)
/-- What is wrapped comes before a return value that was set. -/
theorem execCall_wrong4 : ¬ExecCallL (fun a => do let r ← effectM a.1 a.2.1 a.2.2; if r ≠ defaultV then return r else do let x ← readP a.1 "_mock_wraps"; if x ≠ .none then callV x a.2.1 a.2.2 else readP a.1 "return_value") := execCall_wrong (efctW ok no no ok (o 3) (o 6)) (by decide +kernel)
/-- An iterable gives its exceptions back. -/
theorem execCall_wrong5 : ¬ExecCallL (fun a => do let e ← readP a.1 "side_effect"; let _ ← isA "_is_exception" [e]; let _ ← isA "_callable" [e]; call "next" [e]) := execCall_wrong ⟨fun c s => if c.fn = cs "_is_exception" then (if c.args = [.obj 5] then no else yes, s.attrs) else (efctW (o 5) no no (ax TE) ok ok).run c s, fun _ _ => ([], none)⟩ (by decide +kernel)

/-! ### _increment_mock_call -/
def IncCallL (p : FnArgs → Nat → World → S → Option (R V)) : Prop := ∀ a : FnArgs, LoopFrom (IncStepAt a.1 a.2.1 a.2.2) none (p a)
def incCall (a : FnArgs) (n : Nat) : World → S → Option (R V) := loopM (incStep a.1 a.2.1 a.2.2) n none
theorem incCall_law : IncCallL incCall := fun _ => loop_from incStep_iff _
/-- A mock with the name n and a parent with the name m; par: is it an attribute of it? up: the next parent -/
def chainW (n m : A) (par : A := o 12) (up : A := ok) : World := ⟨fun c s =>
  (if c.fn = cs "getattr" then (match c.args with
      | [.obj 1, .str a] => if a = cs "_mock_new_parent" then o 10 else if a = cs "_mock_name" then .ok (st "f") else if a = cs "_mock_new_name" then n else if a = cs "_mock_parent" then par else o 5
      | [.obj 10, .str a] => if a = cs "_mock_new_parent" then up else if a = cs "_mock_name" then .ok (st "p") else if a = cs "_mock_new_name" then m else if a = cs "_mock_parent" then ok else o 6
      | [.obj 13, _] => ok | _ => o 7)
    else if c.fn = cs "len" then .ok (.int 4) else if c.fn = cs "_Call" then o 8 else ok, s.attrs), fun _ _ => ([], none)⟩
theorem incCall_wrong {p : FnArgs → Nat → World → S → Option (R V)} (w) (d : (seen clNs (p passA 5 w ab)).isSome = true ∧ (seen clNs (incCall passA 5 w ab)).isSome = true ∧ seen clNs (p passA 5 w ab) ≠ seen clNs (incCall passA 5 w ab)) : ¬IncCallL p := fun L =>
  loop_wrong (p := fun n _ => p passA n) incStep_iff clNs 5 none w ab d (L passA)
/-- The parents are not told. -/
theorem incCall_wrong1 : ¬IncCallL (fun a => always (lost (do let _ ← countUp a.1 a.2.1 a.2.2; return .none))) := incCall_wrong (chainW (.ok (st "f")) (.ok (st ""))) (by decide +kernel)
/-- A dot stands before "()" too. -/
theorem incCall_wrong2 : ¬IncCallL (fun a n w s => (incCall a n w s).map fun r => (r.1, { r.2 with log := r.2.log.map fun c => if c.args = [V.list [st "m()", V.list a.2.1, dictV a.2.2]] then { c with args := [V.list [st "m.()", V.list a.2.1, dictV a.2.2]] } else c })) :=
  incCall_wrong (chainW (.ok (st "()")) (.ok (st "m")) (up := o 13)) (by decide +kernel)
/-- The count grows by one, whatever is in the list. -/
theorem incCall_wrong3 : ¬IncCallL (fun a n w s => incCall a n { w with run := fun c s => if c.fn = cs "len" then (.ok (.int 1), s.attrs) else w.run c s } s) := incCall_wrong (chainW (.ok (st "f")) (.ok (st ""))) (by decide +kernel)
/-- method_calls is told of, also when the mock is no attribute (`_mock_parent` is None). -/
theorem incCall_wrong4 : ¬IncCallL (fun a n w s => incCall a n { w with run := fun c s => if c.args = [.obj 1, st "_mock_parent"] then (o 12, s.attrs) else w.run c s } s) := incCall_wrong (chainW (.ok (st "()")) (.ok (st "")) ok) (by decide +kernel)

/-! ### CallableMixin.__init__ -/
abbrev MixInitArgs := V × MixArgs
def MixInitL (p : MixInitArgs → M V) : Prop := Obeys (fun a => MixInitAt a.1 a.2) p
def mixInitA (a : MixInitArgs) : M V := mixInit a.1 a.2
theorem mixInit_law : MixInitL mixInitA := obeys fun _ _ _ _ => mixInit_iff
def miW : World := ckW [("__dict__", o 5), ("__init__", o 6)] [] [("_safe_super", o 7)]
theorem mixInit_wrong {p} (a : MixArgs) (d : look clNs (p (me1, a) miW ab) ≠ look clNs (mixInitA (me1, a) miW ab)) : ¬MixInitL p := not_obeys (f := mixInitA) (fun _ _ _ _ => mixInit_iff) clNs _ _ ab d
/-- return_value=None is the default. -/
theorem mixInit_wrong1 : ¬MixInitL (fun a => mixInitA (a.1, { a.2 with ret := some (dflt a.2.ret .none) })) := mixInit_wrong {} (by decide +kernel)
/-- _new_name=None is the default. -/
theorem mixInit_wrong2 : ¬MixInitL (fun a => mixInitA (a.1, { a.2 with newName := some (dflt a.2.newName .none) })) := mixInit_wrong {} (by decide +kernel)
/-- wraps is not passed on. -/
theorem mixInit_wrong3 : ¬MixInitL (fun a => mixInitA (a.1, { a.2 with wraps := none })) := mixInit_wrong { wraps := some (.obj 3) } (by decide +kernel)
/-- The other keyword arguments are dropped. -/
theorem mixInit_wrong4 : ¬MixInitL (fun a => mixInitA (a.1, { a.2 with kw := [] })) := mixInit_wrong { kw := [(cs "a", .int 1)] } (by decide +kernel)
/-- side_effect is dropped. -/
theorem mixInit_wrong5 : ¬MixInitL (fun a => mixInitA (a.1, { a.2 with side := none })) := mixInit_wrong { side := some (.obj 3) } (by decide +kernel)

/-! ### _try_iter, return_value, side_effect, __class__ -/
def TryIterL (p : V → M V) : Prop := Obeys TryIterAt p
theorem tryIter_law : TryIterL tryIter := obeys fun _ _ _ _ => tryIter_iff
theorem tryIter_wrong {p} (w) (d : look clNs (p me1 w ab) ≠ look clNs (tryIter me1 w ab)) : ¬TryIterL p := not_obeys (f := tryIter) (fun _ _ _ _ => tryIter_iff) clNs _ w ab d
def tiW (exc c i : A) : World := ckW [] [] [("_is_exception", exc), ("_callable", c), ("iter", i)]
/-- What cannot be iterated is an error at once. -/
theorem tryIter_wrong1 : ¬TryIterL (fun v => do if v = .none then return v else if (← isA "_is_exception" [v]) = true then return v else if (← isA "_callable" [v]) = true then return v else call "iter" [v]) := tryIter_wrong (tiW no no (.error TE)) (by decide +kernel)
/-- Each exception of iter() is put aside. -/
theorem tryIter_wrong2 : ¬TryIterL (fun v => tryX (tryIter v) ["Exception"] fun _ => return v) := tryIter_wrong (tiW no no (.error AE)) (by decide +kernel)
/-- A callable that can be iterated is iterated. -/
theorem tryIter_wrong3 : ¬TryIterL (fun v => tryIter v >>= fun _ => call "iter" [v]) := tryIter_wrong (tiW no yes (o 5)) (by decide +kernel)
def GetReturnL (p : V → M V) : Prop := Obeys GetReturnAt p
theorem getReturn_law : GetReturnL getReturn := obeys fun _ _ _ _ => getReturn_iff
def grW (v d x : A) : World := ckW [("_mock_return_value", v), ("_mock_delegate", d), ("return_value", o 3), ("_mock_wraps", x), ("_get_child_mock", o 5)] [(.obj 5, o 6)]
theorem getReturn_wrong {p} (w) (d : look clNs (p me1 w ab) ≠ look clNs (getReturn me1 w ab)) : ¬GetReturnL p := not_obeys (f := getReturn) (fun _ _ _ _ => getReturn_iff) clNs _ w ab d
/-- The new mock is not kept: each read gives another one. -/
theorem getReturn_wrong1 : ¬GetReturnL (fun a => fun w s => getReturn a w s |> fun r => (r.1, { r.2 with log := r.2.log.filter fun c => c.fn ≠ cs "setattr" })) := getReturn_wrong (grW dfl ok ok) (by decide +kernel)
/-- With wraps a new mock is made too. -/
theorem getReturn_wrong2 : ¬GetReturnL (fun a w s => getReturn a { w with run := fun c s => if c.args = [me1, st "_mock_wraps"] then (ok, s.attrs) else w.run c s } s) := getReturn_wrong (grW dfl ok (o 8)) (by decide +kernel)
/-- The delegate is not asked. -/
theorem getReturn_wrong3 : ¬GetReturnL (fun a => do let r ← readP a "_mock_return_value"; let _ ← readP a "_mock_delegate"; return r) := getReturn_wrong (grW (o 7) (o 2) ok) (by decide +kernel)
def SetReturnL (p : V × V → M V) : Prop := Obeys (fun a => SetReturnAt a.1 a.2) p
def setReturnA (a : V × V) : M V := setReturn a.1 a.2
theorem setReturn_law : SetReturnL setReturnA := obeys fun _ _ _ _ => setReturn_iff
theorem setReturn_wrong {p} (w) (d : look clNs (p (me1, .obj 2) w ab) ≠ look clNs (setReturnA (me1, .obj 2) w ab)) : ¬SetReturnL p := not_obeys (f := setReturnA) (fun _ _ _ _ => setReturn_iff) clNs _ w ab d
/-- The value does not learn its parent. -/
theorem setReturn_wrong1 : ¬SetReturnL (fun a => lost (setV a.1 "_mock_return_value" a.2)) := setReturn_wrong (grW ok ok ok) (by decide +kernel)
/-- The delegate and the mock are both set. -/
theorem setReturn_wrong2 : ¬SetReturnL (fun a => do let _ ← setReturnA a; lost (setV a.1 "_mock_return_value" a.2)) := setReturn_wrong (grW ok (o 3) ok) (by decide +kernel)
/-- '()' is the name for method_calls too. -/
theorem setReturn_wrong3 : ¬SetReturnL (fun a => altered (renamed "_check_and_set_parent" fun c => { c with args := [a.1, a.2, st "()", st "()"] }) (setReturnA a)) := setReturn_wrong (grW ok ok ok) (by decide +kernel)
def GetEffectL (p : V → M V) : Prop := Obeys GetEffectAt p
theorem getEffect_law : GetEffectL getEffect := obeys fun _ _ _ _ => getEffect_iff
def geW (d f : A) (exc : A := no) : World := ckW [("_mock_delegate", d), ("_mock_side_effect", o 9), ("side_effect", f)] [] [("callable", no), ("isinstance", no), ("_is_exception", exc), ("_MockIter", o 7)]
theorem getEffect_wrong {p} (w) (d : look clNs (p me1 w ab) ≠ look clNs (getEffect me1 w ab)) : ¬GetEffectL p := not_obeys (f := getEffect) (fun _ _ _ _ => getEffect_iff) clNs _ w ab d
/-- An iterable of the delegate is given as it is: each call begins it again. -/
theorem getEffect_wrong1 : ¬GetEffectL (fun a => do let d ← readP a "_mock_delegate"; if d = .none then readP a "_mock_side_effect" else readP d "side_effect") := getEffect_wrong (geW (o 3) (o 4)) (by decide +kernel)
/-- An exception is iterated. -/
theorem getEffect_wrong2 : ¬GetEffectL (fun a w s => getEffect a { w with run := fun c s => if c.fn = cs "_is_exception" then (no, s.attrs) else w.run c s } s) := getEffect_wrong (geW (o 3) (o 4) yes) (by decide +kernel)
/-- The iterator is not kept in the delegate. -/
theorem getEffect_wrong3 : ¬GetEffectL (fun a => fun w s => getEffect a w s |> fun r => (r.1, { r.2 with log := r.2.log.filter fun c => c.fn ≠ cs "setattr" })) := getEffect_wrong (geW (o 3) (o 4)) (by decide +kernel)
def SetEffectL (p : V × V → M V) : Prop := Obeys (fun a => SetEffectAt a.1 a.2) p
def setEffectA (a : V × V) : M V := setEffect a.1 a.2
theorem setEffect_law : SetEffectL setEffectA := obeys fun _ _ _ _ => setEffect_iff
def seW (d : A) : World := ckW [("_mock_delegate", d)] [] [("_try_iter", o 7)]
theorem setEffect_wrong {p} (w) (d : look clNs (p (me1, .obj 2) w ab) ≠ look clNs (setEffectA (me1, .obj 2) w ab)) : ¬SetEffectL p := not_obeys (f := setEffectA) (fun _ _ _ _ => setEffect_iff) clNs _ w ab d
/-- The value is kept as it was given. -/
theorem setEffect_wrong1 : ¬SetEffectL (fun a => do let _ ← call "_try_iter" [a.2]; let d ← readP a.1 "_mock_delegate"; if d = .none then lost (setV a.1 "_mock_side_effect" a.2) else lost (setV d "side_effect" a.2)) := setEffect_wrong (seW ok) (by decide +kernel)
theorem setEffect_wrong2 : ¬SetEffectL (fun a => do let v ← call "_try_iter" [a.2]; let _ ← readP a.1 "_mock_delegate"; lost (setV a.1 "_mock_side_effect" v)) := setEffect_wrong (seW (o 3)) (by decide +kernel)
theorem setEffect_wrong3 : ¬SetEffectL (fun a => do let _ ← setEffectA a; return a.2) := setEffect_wrong (seW ok) (by decide +kernel)
def MockClassL (p : V → M V) : Prop := Obeys MockClassAt p
theorem mockClass_law : MockClassL mockClass := obeys fun _ _ _ _ => mockClass_iff
theorem mockClass_wrong {p} (w) (d : look clNs (p me1 w ab) ≠ look clNs (mockClass me1 w ab)) : ¬MockClassL p := not_obeys (f := mockClass) (fun _ _ _ _ => mockClass_iff) clNs _ w ab d
def mcW (c : A) : World := ckW [("_spec_class", c)] [] [("type", o 8)]
theorem mockClass_wrong1 : ¬MockClassL (fun a => call "type" [a]) := mockClass_wrong (mcW (o 3)) (by decide +kernel)
theorem mockClass_wrong2 : ¬MockClassL (fun a => readP a "_spec_class") := mockClass_wrong (mcW ok) (by decide +kernel)
theorem mockClass_wrong3 : ¬MockClassL (fun a => do call "type" [← mockClass a]) := mockClass_wrong (mcW (o 3)) (by decide +kernel)

/-! ### _check_and_set_parent, attach_mock, mock_add_spec, _check_spec_arg_typos -/
abbrev ParentArgs := V × V × V × V
def SetParentL (p : ParentArgs → Nat → World → S → Option (R V)) : Prop := ∀ a : ParentArgs, LoopFrom (ParentStepAt a.1 a.2.1 a.2.2.1 a.2.2.2) none (p a)
def setParent (a : ParentArgs) (n : Nat) : World → S → Option (R V) := loopM (parentStep a.1 a.2.1 a.2.2.1 a.2.2.2) n none
theorem setParent_law : SetParentL setParent := fun _ => loop_from parentStep_iff _
def spA : ParentArgs := (me1, .obj 2, st "f", st "g")
/-- up: _mock_new_parent of the parent; n: _mock_name of the value -/
def spW (up : A) (n : A := ok) : World := ⟨fun c s =>
  (if c.fn = cs "getattr" then (match c.args with | [.obj 1, _] => up | [.obj 3, .str a] => if a = cs "_mock_name" then n else ok | _ => ok)
    else if c.fn = cs "_extract_mock" then o 3 else if c.fn = cs "_is_instance_mock" then yes else ok, s.attrs), fun _ _ => ([], none)⟩
theorem setParent_wrong {p : ParentArgs → Nat → World → S → Option (R V)} (w) (d : (seen clNs (p spA 5 w ab)).isSome = true ∧ (seen clNs (setParent spA 5 w ab)).isSome = true ∧ seen clNs (p spA 5 w ab) ≠ seen clNs (setParent spA 5 w ab)) : ¬SetParentL p := fun L =>
  loop_wrong (p := fun n _ => p spA n) parentStep_iff clNs 5 none w ab d (L spA)
/-- A mock that is above its new parent becomes a child of itself. -/
theorem setParent_wrong1 : ¬SetParentL (fun a => always (do let v ← call "_extract_mock" [a.2.1]; let _ ← isA "_is_instance_mock" [v]; let _ ← hasPlace v; let _ ← readP a.1 "_mock_new_parent"; let _ ← setV v "_mock_new_parent" a.1; let _ ← setV v "_mock_new_name" a.2.2.2; return .bool true)) := setParent_wrong (spW (o 3)) (by decide +kernel)
/-- A mock with a name gets another parent. -/
theorem setParent_wrong2 : ¬SetParentL (fun a n w s => setParent a n { w with run := fun c s => if c.args = [.obj 3, st "_mock_name"] then (ok, s.attrs) else w.run c s } s) := setParent_wrong (spW ok (.ok (st "x"))) (by decide +kernel)
/-- name is taken for new_name. -/
theorem setParent_wrong3 : ¬SetParentL (fun a => setParent (a.1, a.2.1, a.2.2.1, a.2.2.1)) := setParent_wrong (spW ok) (by decide +kernel)
theorem setParent_wrong4 : ¬SetParentL (fun a n w s => (setParent a n w s).map fun r => (r.1.map fun _ => .none, r.2)) := setParent_wrong (spW ok) (by decide +kernel)
abbrev AttachMockArgs := V × V × V
def AttachMockL (p : AttachMockArgs → M V) : Prop := Obeys (fun a => AttachMockAt a.1 a.2.1 a.2.2) p
def attachMockA (a : AttachMockArgs) : M V := attachMock a.1 a.2.1 a.2.2
theorem attachMock_law : AttachMockL attachMockA := obeys fun _ _ _ _ => attachMock_iff
def amW : World := ckW [] [] [("_extract_mock", o 5)]
theorem attachMock_wrong {p} (d : look clNs (p (me1, .obj 2, st "a") amW ab) ≠ look clNs (attachMockA (me1, .obj 2, st "a") amW ab)) : ¬AttachMockL p := not_obeys (f := attachMockA) (fun _ _ _ _ => attachMock_iff) clNs _ _ ab d
/-- The mock inside is attached, not what was given. -/
theorem attachMock_wrong1 : ¬AttachMockL (fun a => altered (renamed "setattr" fun c => if c.args = [me1, st "a", .obj 2] then { c with args := [me1, st "a", .obj 5] } else c) (attachMockA a)) := attachMock_wrong (by decide +kernel)
/-- _mock_name becomes None. -/
theorem attachMock_wrong2 : ¬AttachMockL (fun a => altered (renamed "setattr" fun c => if c.args = [.obj 5, st "_mock_name", st ""] then { c with args := [.obj 5, st "_mock_name", .none] } else c) (attachMockA a)) := attachMock_wrong (by decide +kernel)
/-- It keeps its old parent. -/
theorem attachMock_wrong3 : ¬AttachMockL (fun a => lost (call "setattr" [a.1, a.2.2, a.2.1])) := attachMock_wrong (by decide +kernel)
abbrev AddSpecArgs := (V × V) × Option V
def AddSpecL (p : AddSpecArgs → M V) : Prop := Obeys (fun a => AddSpecAt a.1.1 a.1.2 a.2) p
def addSpecA (a : AddSpecArgs) : M V := addSpec a.1.1 a.1.2 a.2
theorem addSpec_law : AddSpecL addSpecA := obeys fun _ _ _ _ => addSpec_iff
theorem addSpec_wrong {p} (b) (d : look clNs (p ((me1, .obj 2), b) (ckW [("_mock_add_spec", o 5)] [(.obj 5, o 6)]) ab) ≠ look clNs (addSpecA ((me1, .obj 2), b) (ckW [("_mock_add_spec", o 5)] [(.obj 5, o 6)]) ab)) : ¬AddSpecL p := not_obeys (f := addSpecA) (fun _ _ _ _ => addSpec_iff) clNs _ _ ab d
theorem addSpec_wrong1 : ¬AddSpecL (fun a => addSpecA (a.1, some (dflt a.2 (.bool true)))) := addSpec_wrong none (by decide +kernel)
theorem addSpec_wrong2 : ¬AddSpecL (fun a => addSpecA (a.1, none)) := addSpec_wrong (some (.bool true)) (by decide +kernel)
/-- The answer of _mock_add_spec -/
theorem addSpec_wrong3 : ¬AddSpecL (fun a => meth a.1.1 "_mock_add_spec" [a.1.2, dflt a.2 (.bool false)]) := addSpec_wrong none (by decide +kernel)
def TyposL (p : Names → M V) : Prop := Obeys (fun k _ => TyposAt k) p
def typosA (kw : Names) : M V := typos kw ["autospect", "auto_spec", "set_spec"]
theorem typos_law : TyposL typosA := obeys fun _ _ _ _ => typos_iff
theorem typos_wrong {p} (k) (d : look clNs (p k w0 ab) ≠ look clNs (typosA k w0 ab)) : ¬TyposL p := not_obeys (f := typosA) (fun _ _ _ _ => typos_iff) clNs _ w0 ab d
theorem typos_wrong1 : ¬TyposL (fun k => typos k ["autospect", "auto_spec"]) := typos_wrong [(cs "set_spec", .none)] (by decide +kernel)
/-- The first key that is wrong, not the first of the three names -/
theorem typos_wrong2 : ¬TyposL (fun k => typos k ["set_spec", "auto_spec", "autospect"]) := typos_wrong [(cs "set_spec", .none), (cs "autospect", .none)] (by decide +kernel)
/-- The good spelling is refused. -/
theorem typos_wrong3 : ¬TyposL (fun k => typos k ["autospect", "auto_spec", "set_spec", "autospec"]) := typos_wrong [(cs "autospec", .none)] (by decide +kernel)

/-! ### What the entries say -/
def MockCallsHere : Prop := CallMockL callMockA ∧ MockCallL mockCallA ∧ ExecCallL execCallA ∧ IncCallL incCall ∧ MixInitL mixInitA ∧ PassL noCheckSig
theorem mockCallsHere : MockCallsHere := ⟨callMock_law, mockCall_law, execCall_law, incCall_law, mixInit_law, pass_law⟩
def MockValuesHere : Prop := GetReturnL getReturn ∧ SetReturnL setReturnA ∧ GetEffectL getEffect ∧ SetEffectL setEffectA ∧ TryIterL tryIter ∧ MiInitL miInit ∧ MiNextL miNext ∧ MockClassL mockClass
theorem mockValuesHere : MockValuesHere := ⟨getReturn_law, setReturn_law, getEffect_law, setEffect_law, tryIter_law, miInit_law, miNext_law, mockClass_law⟩
def MockParentsHere : Prop := SetParentL setParent ∧ AttachMockL attachMockA ∧ AddSpecL addSpecA ∧ TyposL typosA ∧ PassL plainInit
theorem mockParentsHere : MockParentsHere := ⟨setParent_law, attachMock_law, addSpec_law, typos_law, pass_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
