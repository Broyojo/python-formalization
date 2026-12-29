import PyLean.TextLibs.Ut.CallsWrong
import PyLean.TextLibs.Ut.Awaits

/-! The laws of Ut/Awaits.lean (AsyncMockMixin of Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### __init__ -/
abbrev AmArgs := FnArgs × V
def AmInitL (p : AmArgs → M V) : Prop := Obeys (fun a => AmInitAt a.1.1 a.1.2.1 a.1.2.2 a.2) p
def amInitA (a : AmArgs) : M V := amInit a.1.1 a.1.2.1 a.1.2.2 a.2
theorem amInit_law : AmInitL amInitA := obeys fun _ _ _ _ => amInit_iff
def aiW : World := ckW [("__dict__", o 5)] [] [("NonCallableMock", o 7), ("_CallList", o 8), ("bool", yes)]
theorem amInit_wrong {p} (g : V) (d : look clNs (p (passA, g) aiW ab) ≠ look clNs (amInitA (passA, g) aiW ab)) : ¬AmInitL p := not_obeys (f := amInitA) (fun _ _ _ _ => amInit_iff) clNs _ aiW ab d
/-- The keyword arguments are dropped. -/
theorem amInit_wrong1 : ¬AmInitL (fun a => amInitA ((a.1.1, a.1.2.1, []), a.2)) := amInit_wrong .none (by decide +kernel)
/-- The code has no CO_COROUTINE. -/
theorem amInit_wrong2 : ¬AmInitL (fun a => altered (renamed "setattr" fun c => if c.args = [.obj 7, st "co_flags", .int 140] then { c with args := [.obj 7, st "co_flags", .int 12] } else c) (amInitA a)) := amInit_wrong .none (by decide +kernel)
/-- The signature of CodeType is made anew each time. -/
theorem amInit_wrong3 : ¬AmInitL (fun a => amInitA (a.1, .none)) := amInit_wrong (.obj 9) (by decide +kernel)
/-- The name is that of a function. -/
theorem amInit_wrong4 : ¬AmInitL (fun a => altered (renamed "[]=" fun c => if c.args = [.obj 5, st "__name__", st "AsyncMock"] then { c with args := [.obj 5, st "__name__", st "Mock"] } else c) (amInitA a)) := amInit_wrong .none (by decide +kernel)
/-- One dict of the module is the __kwdefaults__ of every mock. -/
theorem amInit_wrong5 : ¬AmInitL (fun a => altered (renamed "[]=" fun c => if (c.args.drop 1).take 1 = [st "__kwdefaults__"] then { c with args := [.obj 5, st "__kwdefaults__", .dict (V.list [.int 0, .int 0, .dict .nil])] } else c) (amInitA a)) := amInit_wrong .none (by decide +kernel)

/-! ### _execute_mock_call -/
def ExecCoroL (p : FnArgs → M V) : Prop := Obeys (fun a => ExecCoroAt a.1 a.2.1 a.2.2) p
def execCoroA (a : FnArgs) : M V := execCoro a.1 a.2.1 a.2.2
theorem execCoro_law : ExecCoroL execCoroA := obeys fun _ _ _ _ => execCoro_iff
/-- c: is the side effect callable? co: iscoroutinefunction; r: next(); x: _mock_wraps -/
def ecW (e c co r x : A) : World := ckW [("await_count", .ok (.int 4)), ("await_args_list", o 3), ("append", o 4), ("side_effect", e), ("_mock_return_value", dfl), ("return_value", o 9), ("_mock_wraps", x)] [(.obj 5, o 6), (.obj 12, o 13)]
  [("_is_exception", no), ("_callable", c), ("iscoroutinefunction", co), ("next", r), ("await", o 7), ("_Call", o 8)]
theorem execCoro_wrong {p} (w) (d : look clNs (p passA w ab) ≠ look clNs (execCoroA passA w ab)) : ¬ExecCoroL p := not_obeys (f := execCoroA) (fun _ _ _ _ => execCoro_iff) clNs _ w ab d
/-- The end of an iterable is a RuntimeError, as in any coroutine. -/
theorem execCoro_wrong1 : ¬ExecCoroL (fun a w s => execCoroA a { w with run := fun c s => match w.run c s with | (.error e, s) => (.error (if e.is "StopIteration" = true then builtinX "RuntimeError" [] (cs "coroutine raised StopIteration") else e), s) | r => r } s) :=
  execCoro_wrong (ecW (o 5) no no (.error (builtinX "StopIteration" [])) ok) (by decide +kernel)
/-- What a coroutine function gives is not awaited. -/
theorem execCoro_wrong2 : ¬ExecCoroL (fun a w s => execCoroA a { w with run := fun c s => if c.fn = cs "iscoroutinefunction" then (no, s.attrs) else w.run c s } s) := execCoro_wrong (ecW (o 5) yes yes ok ok) (by decide +kernel)
/-- The await is not counted: only the call is. -/
theorem execCoro_wrong3 : ¬ExecCoroL execCallA := execCoro_wrong (ecW ok no no ok ok) (by decide +kernel)
/-- What is wrapped is called without the keyword arguments. -/
theorem execCoro_wrong4 : ¬ExecCoroL (fun a => altered (renamed "()" fun c => { c with kw := [] }) (execCoroA a)) := execCoro_wrong (ecW ok no no ok (o 12)) (by decide +kernel)

/-! ### The asserts on the number of awaits -/
def awW (n name : A) : World := ckW [("await_count", n), ("_mock_name", name), ("assert_awaited_with", o 5)] [(.obj 5, o 6)] [("format", .ok (st "n"))]
def AwaitedOneL (p : V → M V) : Prop := Obeys AwaitedOneAt p
theorem awaitedOne_law : AwaitedOneL awaitedOne := obeys fun _ _ _ _ => awaitedOne_iff
theorem awaitedOne_wrong {p} (n : Int) (name : A) (d : look clNs (p me1 (awW (.ok (.int n)) name) ab) ≠ look clNs (awaitedOne me1 (awW (.ok (.int n)) name) ab)) : ¬AwaitedOneL p := not_obeys (f := awaitedOne) (fun _ _ _ _ => awaitedOne_iff) clNs _ _ ab d
/-- Exactly one await -/
theorem awaitedOne_wrong1 : ¬AwaitedOneL awaitedOnce := awaitedOne_wrong 2 ok (by decide +kernel)
/-- The name in quotes, as assert_called has it -/
theorem awaitedOne_wrong2 : ¬AwaitedOneL (fun a => retold (fun _ => cs "Expected 'mock' to have been awaited.") (awaitedOne a)) := awaitedOne_wrong 0 ok (by decide +kernel)
/-- 'mock' for each name -/
theorem awaitedOne_wrong3 : ¬AwaitedOneL (fun a => do if (← isNum (← readP a "await_count") 0) = true then do let _ ← readP a "_mock_name"; raise (failT (cs "Expected mock to have been awaited.")) else return .none) := awaitedOne_wrong 0 (.ok (st "f")) (by decide +kernel)
def AwaitedOnceL (p : V → M V) : Prop := Obeys AwaitedOnceAt p
theorem awaitedOnce_law : AwaitedOnceL awaitedOnce := obeys fun _ _ _ _ => awaitedOnce_iff
theorem awaitedOnce_wrong {p} (n : Int) (d : look clNs (p me1 (awW (.ok (.int n)) ok) ab) ≠ look clNs (awaitedOnce me1 (awW (.ok (.int n)) ok) ab)) : ¬AwaitedOnceL p := not_obeys (f := awaitedOnce) (fun _ _ _ _ => awaitedOnce_iff) clNs _ _ ab d
/-- More than one await is let pass. -/
theorem awaitedOnce_wrong1 : ¬AwaitedOnceL awaitedOne := awaitedOnce_wrong 2 (by decide +kernel)
/-- The text of assert_called_once -/
theorem awaitedOnce_wrong2 : ¬AwaitedOnceL (fun a => do if (← isNum (← readP a "await_count") 1) = true then return .none else do
    let n ← shown (← mockName a); let c ← shown (← readP a "await_count"); raise (failT (cs "Expected " ++ (n ++ (cs " to have been awaited once. Called " ++ (c ++ cs " times.")))))) := awaitedOnce_wrong 2 (by decide +kernel)
theorem awaitedOnce_wrong3 : ¬AwaitedOnceL (fun a => quiet (awaitedOnce a) "AssertionError") := awaitedOnce_wrong 2 (by decide +kernel)
def NotAwaitedL (p : V → M V) : Prop := Obeys NotAwaitedAt p
theorem notAwaited_law : NotAwaitedL notAwaited := obeys fun _ _ _ _ => notAwaited_iff
theorem notAwaited_wrong {p} (n : Int) (d : look clNs (p me1 (awW (.ok (.int n)) ok) ab) ≠ look clNs (notAwaited me1 (awW (.ok (.int n)) ok) ab)) : ¬NotAwaitedL p := not_obeys (f := notAwaited) (fun _ _ _ _ => notAwaited_iff) clNs _ _ ab d
/-- Only one await is refused. -/
theorem notAwaited_wrong1 : ¬NotAwaitedL (fun a => do if (← isNum (← readP a "await_count") 1) = true then notAwaited a else return .none) := notAwaited_wrong 2 (by decide +kernel)
theorem notAwaited_wrong2 : ¬NotAwaitedL awaitedOne := notAwaited_wrong 2 (by decide +kernel)
theorem notAwaited_wrong3 : ¬NotAwaitedL (fun a => quiet (notAwaited a) "AssertionError") := notAwaited_wrong 2 (by decide +kernel)
def AwaitedOnceWithL (p : FnArgs → M V) : Prop := Obeys (fun a => AwaitedOnceWithAt a.1 a.2.1 a.2.2) p
def awaitedOnceWithA (a : FnArgs) : M V := awaitedOnceWith a.1 a.2.1 a.2.2
theorem awaitedOnceWith_law : AwaitedOnceWithL awaitedOnceWithA := obeys fun _ _ _ _ => awaitedOnceWith_iff
theorem awaitedOnceWith_wrong {p} (n : Int) (d : look clNs (p passA (awW (.ok (.int n)) ok) ab) ≠ look clNs (awaitedOnceWithA passA (awW (.ok (.int n)) ok) ab)) : ¬AwaitedOnceWithL p := not_obeys (f := awaitedOnceWithA) (fun _ _ _ _ => awaitedOnceWith_iff) clNs _ _ ab d
/-- The arguments are not looked at. -/
theorem awaitedOnceWith_wrong1 : ¬AwaitedOnceWithL (fun a => awaitedOnce a.1) := awaitedOnceWith_wrong 1 (by decide +kernel)
theorem awaitedOnceWith_wrong2 : ¬AwaitedOnceWithL (fun a => awaitedOnceWithA (a.1, a.2.1, [])) := awaitedOnceWith_wrong 1 (by decide +kernel)
theorem awaitedOnceWith_wrong3 : ¬AwaitedOnceWithL (fun a => lost (awaitedOnceWithA a)) := awaitedOnceWith_wrong 1 (by decide +kernel)
/-- The last await decides. -/
theorem awaitedOnceWith_wrong4 : ¬AwaitedOnceWithL (fun a => do let _ ← readP a.1 "await_count"; methK a.1 "assert_awaited_with" a.2.1 a.2.2) := awaitedOnceWith_wrong 2 (by decide +kernel)

/-! ### The asserts on the arguments, reset_mock -/
def AwaitedWithL (p : FnArgs → M V) : Prop := Obeys (fun a => AwaitedWithAt a.1 a.2.1 a.2.2) p
def awaitedWithA (a : FnArgs) : M V := awaitedWith a.1 a.2.1 a.2.2
theorem awaitedWith_law : AwaitedWithL awaitedWithA := obeys fun _ _ _ _ => awaitedWith_iff
def adW (args e ne exc : A) : World := ckW [("await_args", args), ("await_args_list", .ok (V.list [.obj 21, .obj 22])), ("_call_matcher", o 5), ("_format_mock_call_signature", o 6), ("_format_mock_failure_message", o 6)] [(.obj 5, e), (.obj 6, .ok (st "f(1)"))]
  [("!=", ne), ("isinstance", exc), ("_Call", o 8), ("_AnyComparer", o 9), ("in", no)]
theorem awaitedWith_wrong {p} (w) (d : look ckNs (p passA w ab) ≠ look ckNs (awaitedWithA passA w ab)) : ¬AwaitedWithL p := not_obeys (f := awaitedWithA) (fun _ _ _ _ => awaitedWith_iff) ckNs _ w ab d
theorem awaitedWith_wrong1 : ¬AwaitedWithL (fun a => do if (← readP a.1 "await_args") = .none then return .none else awaitedWithA a) := awaitedWith_wrong (adW ok ok no no) (by decide +kernel)
theorem awaitedWith_wrong2 : ¬AwaitedWithL (fun a => causeless (awaitedWithA a)) := awaitedWith_wrong (adW (o 3) (ax TE) yes yes) (by decide +kernel)
/-- action='await' is left out: the text speaks of a call. -/
theorem awaitedWith_wrong3 : ¬AwaitedWithL (fun a => altered (renamed "()" fun c => if c.args.head? = some (.obj 6) then { c with kw := [] } else c) (awaitedWithA a)) := awaitedWith_wrong (adW (o 3) (o 4) yes no) (by decide +kernel)
def AnyAwaitedL (p : FnArgs → M V) : Prop := Obeys (fun a => AnyAwaitedAt a.1 a.2.1 a.2.2) p
def anyAwaitedA (a : FnArgs) : M V := anyAwaited a.1 a.2.1 a.2.2
theorem anyAwaited_law : AnyAwaitedL anyAwaitedA := obeys fun _ _ _ _ => anyAwaited_iff
theorem anyAwaited_wrong {p} (w) (d : look ckNs (p passA w ab) ≠ look ckNs (anyAwaitedA passA w ab)) : ¬AnyAwaitedL p := not_obeys (f := anyAwaitedA) (fun _ _ _ _ => anyAwaited_iff) ckNs _ w ab d
theorem anyAwaited_wrong1 : ¬AnyAwaitedL (fun a => causeless (anyAwaitedA a)) := anyAwaited_wrong (adW ok (ax TE) yes yes) (by decide +kernel)
/-- The calls are looked at, not the awaits. -/
theorem anyAwaited_wrong2 : ¬AnyAwaitedL anyCalledA := anyAwaited_wrong (adW ok (o 4) yes no) (by decide +kernel)
theorem anyAwaited_wrong3 : ¬AnyAwaitedL (fun a => altered (renamed "_AnyComparer" fun c => { c with fn := cs "list" }) (anyAwaitedA a)) := anyAwaited_wrong (adW ok (o 4) yes no) (by decide +kernel)
def HasAwaitsL (p : HasArgs → M V) : Prop := Obeys (fun a => HasAwaitsAt a.1 a.2.1 a.2.2) p
def hasAwaitsA (a : HasArgs) : M V := hasAwaits a.1 a.2.1 a.2.2
theorem hasAwaits_law : HasAwaitsL hasAwaitsA := obeys fun _ _ _ _ => hasAwaits_iff
def haW (e exc within all : A) : World := ⟨fun c s => if c.args = [me1, st "await_args_list"] then ((if s.log.any (fun c => c.fn = cs "in") then .ok (st "[]") else .ok (V.list [.obj 21])), s.attrs) else (hcW e exc within all).run c s, fun _ _ => ([], none)⟩
theorem hasAwaits_wrong {p} (g : Option V) (w) (d : look ckNs (p (me1, calls2, g) w ab) ≠ look ckNs (hasAwaitsA (me1, calls2, g) w ab)) : ¬HasAwaitsL p := not_obeys (f := hasAwaitsA) (fun _ _ _ _ => hasAwaits_iff) ckNs _ w ab d
/-- any_order=True is the default. -/
theorem hasAwaits_wrong1 : ¬HasAwaitsL (fun a => hasAwaitsA (a.1, a.2.1, some (dflt a.2.2 (.bool true)))) := hasAwaits_wrong none (haW (o 4) no no (.ok (V.list [.obj 4]))) (by decide +kernel)
theorem hasAwaits_wrong2 : ¬HasAwaitsL (fun a => hasAwaitsA (a.1, a.2.1, none)) := hasAwaits_wrong (some (.bool true)) (haW (o 4) no no (.ok (V.list [.obj 4]))) (by decide +kernel)
theorem hasAwaits_wrong3 : ¬HasAwaitsL (fun a => causeless (hasAwaitsA a)) := hasAwaits_wrong none (haW (ax TE) yes no (o 9)) (by decide +kernel)
/-- An await that was found stays in the list, so one await stands for two that are expected. -/
theorem hasAwaits_wrong4 : ¬HasAwaitsL (fun a => do
    if a.2.2 = some (.bool true) then quiet (hasAwaitsA a) "AssertionError" else hasAwaitsA a) := hasAwaits_wrong (some (.bool true)) (haW (o 4) no no (.ok (V.list [.obj 4]))) (by decide +kernel)
/-- The calls are looked at, not the awaits. -/
theorem hasAwaits_wrong5 : ¬HasAwaitsL hasCallsA := hasAwaits_wrong none (haW (o 4) no yes (o 9)) (by decide +kernel)
/-- An await that does not fit is found when another one gave the same error text. -/
theorem hasAwaits_wrong6 : ¬HasAwaitsL (fun a => alike (hasAwaitsA a)) := hasAwaits_wrong (some (.bool true)) (haW (.ok (excV 1 TE)) yes no (.ok (V.list [excV 2 TE, excV 3 TE]))) (by decide +kernel)
def ResetAwaitsL (p : FnArgs → M V) : Prop := Obeys (fun a => ResetAwaitsAt a.1 a.2.1 a.2.2) p
def resetAwaitsA (a : FnArgs) : M V := resetAwaits a.1 a.2.1 a.2.2
theorem resetAwaits_law : ResetAwaitsL resetAwaitsA := obeys fun _ _ _ _ => resetAwaits_iff
theorem resetAwaits_wrong {p} (d : look clNs (p passA aiW ab) ≠ look clNs (resetAwaitsA passA aiW ab)) : ¬ResetAwaitsL p := not_obeys (f := resetAwaitsA) (fun _ _ _ _ => resetAwaits_iff) clNs _ aiW ab d
/-- return_value and side_effect do not reach the next class. -/
theorem resetAwaits_wrong1 : ¬ResetAwaitsL (fun a => resetAwaitsA (a.1, a.2.1, [])) := resetAwaits_wrong (by decide +kernel)
/-- await_args stays. -/
theorem resetAwaits_wrong2 : ¬ResetAwaitsL (fun a => do let _ ← call "super().reset_mock" a.2.1 a.2.2; let _ ← setV a.1 "await_count" (.int 0); let l ← call "_CallList"; lost (setV a.1 "await_args_list" l)) := resetAwaits_wrong (by decide +kernel)
theorem resetAwaits_wrong3 : ¬ResetAwaitsL (fun a => call "super().reset_mock" a.2.1 a.2.2) := resetAwaits_wrong (by decide +kernel)

/-! ### What the entries say -/
def AwaitCountHere : Prop := AwaitedOneL awaitedOne ∧ AwaitedOnceL awaitedOnce ∧ NotAwaitedL notAwaited ∧ AwaitedOnceWithL awaitedOnceWithA
theorem awaitCountHere : AwaitCountHere := ⟨awaitedOne_law, awaitedOnce_law, notAwaited_law, awaitedOnceWith_law⟩
def AwaitArgsHere : Prop := AwaitedWithL awaitedWithA ∧ AnyAwaitedL anyAwaitedA ∧ HasAwaitsL hasAwaitsA
theorem awaitArgsHere : AwaitArgsHere := ⟨awaitedWith_law, anyAwaited_law, hasAwaits_law⟩
def AwaitCallHere : Prop := AmInitL amInitA ∧ ExecCoroL execCoroA ∧ ResetAwaitsL resetAwaitsA
theorem awaitCallHere : AwaitCallHere := ⟨amInit_law, execCoro_law, resetAwaits_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
