import PyLean.TextLibs.Ut.KallWrong
import PyLean.TextLibs.Ut.Setup

/-! The laws of Ut/Setup.lean (Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _format_call_signature -/
abbrev SetupArgs := V × V × V
def FormatSigL (p : SetupArgs → M V) : Prop := Obeys (fun a => FormatSigAt a.1 a.2.1 a.2.2) p
def formatSigA (a : SetupArgs) : M V := formatSig a.1 a.2.1 a.2.2
theorem formatSig_law : FormatSigL formatSigA := obeys fun _ _ _ _ => formatSig_iff
theorem formatSig_wrong {p} (a : SetupArgs) (w) (s := ab) (d : look mkNs (p a w s) ≠ look mkNs (formatSigA a w s)) : ¬FormatSigL p := not_obeys (f := formatSigA) (fun _ _ _ _ => formatSig_iff) mkNs a w s d
def k1 : V := dictV [(cs "k", .int 2)]
/-- The name is put in as it is: a % in it stays. -/
def percentKept (a : SetupArgs) : M V := match a.1 with
  | .str t => do let r ← formatSig (st "f") a.2.1 a.2.2; match r with | .str u => return .str (t ++ u.drop 1) | r => return r
  | _ => formatSigA a
theorem formatSig_wrong1 : ¬FormatSigL percentKept := formatSig_wrong (st "a%%", .nil, .dict .nil) w0 (d := by decide +kernel)
/-- `str(arg)` for `repr(arg)` -/
theorem formatSig_wrong2 : ¬FormatSigL (fun a => match a.2.1 with | .cons (.str t) .nil => return .str (cs "f(" ++ (t ++ cs ")")) | _ => formatSigA a) := formatSig_wrong (st "f", V.list [st "x"], .dict .nil) w0 (d := by decide +kernel)
/-- The keyword arguments are left out. -/
theorem formatSig_wrong3 : ¬FormatSigL (fun a => formatSig a.1 a.2.1 (.dict .nil)) := formatSig_wrong (st "f", V.list [.int 1], k1) w0 (d := by decide +kernel)
/-- ', ' in every case -/
theorem formatSig_wrong4 : ¬FormatSigL (fun a => do let r ← formatSigA a; if a.2.1 = .nil ∧ a.2.2 ≠ .dict .nil then return st "f(, k=2)" else return r) := formatSig_wrong (st "f", .nil, k1) w0 (d := by decide +kernel)
/-- A repr that raises is passed over. -/
theorem formatSig_wrong5 : ¬FormatSigL (fun a => tryX (formatSigA a) ["Exception"] fun _ => return st "f(...)") := formatSig_wrong (st "f", V.list [.obj 1], .dict .nil) (tell [.error RT]) (d := by decide +kernel)
/-- `'%s(%%s)' % (name,)` -/
theorem formatSig_wrong6 : ¬FormatSigL (fun a => asWhole (formatSigA a)) := formatSig_wrong (.obj 7, .nil, .dict .nil) (by_ [("str", .ok (st "x"))]) (have_ [("%7", V.list [st "q"])]) (d := by decide +kernel)

/-! ### _setup_func and its functions -/
def SetupFuncL (p : SetupArgs → M V) : Prop := Obeys (fun a => SetupFuncAt a.1 a.2.1 a.2.2) p
def setupFuncA (a : SetupArgs) : M V := setupFunc a.1 a.2.1 a.2.2
theorem setupFunc_law : SetupFuncL setupFuncA := obeys fun _ _ _ _ => setupFunc_iff
theorem setupFunc_wrong {p} (w := w0) (d : look mkNs (p (.obj 1, .obj 2, .obj 3) w ab) ≠ look mkNs (setupFuncA (.obj 1, .obj 2, .obj 3) w ab)) : ¬SetupFuncL p := not_obeys (f := setupFuncA) (fun _ _ _ _ => setupFunc_iff) mkNs _ w ab d
/-- An attribute n of the function gets another value. -/
def setTo (n : String) (v : V) (a : SetupArgs) : M V := altered (renamed "setattr" fun c => match c.args with | [o, .str m, x] => if m = cs n then { c with args := [o, .str m, v] } else { c with args := [o, .str m, x] } | _ => c) (setupFuncA a)
theorem setupFunc_wrong1 : ¬SetupFuncL (setTo "call_count" .none) := setupFunc_wrong (d := by decide +kernel)
theorem setupFunc_wrong2 : ¬SetupFuncL (setTo "called" (.bool true)) := setupFunc_wrong (d := by decide +kernel)
/-- The mock is not told of the function. -/
theorem setupFunc_wrong3 : ¬SetupFuncL (fun a => do setAll a.1 a.2.1 (setupTable a.1 a.2.1 a.2.2); return .none) := setupFunc_wrong (d := by decide +kernel)
/-- assert_called of the function is assert_called_once of the mock. -/
theorem setupFunc_wrong4 : ¬SetupFuncL (fun a => setTo "assert_called" (passOf "assert_called_once" a.2.1) a) := setupFunc_wrong (d := by decide +kernel)
/-- One _CallList for the three -/
theorem setupFunc_wrong5 : ¬SetupFuncL (fun a => do
    let l ← call "_CallList"
    setAll a.1 a.2.1 ((setupTable a.1 a.2.1 a.2.2).map fun x => match x.2 with | .calls => (x.1, .v l) | _ => x)
    let _ ← setV a.2.1 "_mock_delegate" a.1; return .none) := setupFunc_wrong (d := by decide +kernel)
/-- A mock without side_effect is let pass. -/
theorem setupFunc_wrong6 : ¬SetupFuncL (fun a => quiet (setupFuncA a) "AttributeError") := setupFunc_wrong (by_ [("getattr", .error AE)]) (d := by decide +kernel)
def passNames : List String := ["assert_called_with", "assert_called", "assert_not_called", "assert_called_once", "assert_called_once_with", "assert_has_calls", "assert_any_call"]
/-- For each of the seven: mock, args, kwargs -/
def PassOnL (p : String → FnArgs → M V) : Prop := ∀ n ∈ passNames, Obeys (fun a => PassOnAt n a.1 a.2.1 a.2.2) (p n)
def passOnA (n : String) (a : FnArgs) : M V := passOn n a.1 a.2.1 a.2.2
theorem passOn_law : PassOnL passOnA := fun _ _ => obeys fun _ _ _ _ => passOn_iff
def passA : FnArgs := (.obj 1, [.int 2], [(cs "k", .int 3)])
theorem passOn_wrong {p} (n) (h : n ∈ passNames) (w := w0) (d : look mkNs (p n passA w ab) ≠ look mkNs (passOnA n passA w ab)) : ¬PassOnL p := fun L => not_obeys (f := passOnA n) (fun _ _ _ _ => passOn_iff) mkNs passA w ab d (L n h)
theorem passOn_wrong1 : ¬PassOnL (fun n a => passOnA n (a.1, a.2.1, [])) := passOn_wrong "assert_called" (by decide) (w := tell [o 5, o 6]) (d := by decide +kernel)
theorem passOn_wrong2 : ¬PassOnL (fun _ => passOnA "assert_called_with") := passOn_wrong "assert_any_call" (by decide) (d := by decide +kernel)
theorem passOn_wrong3 : ¬PassOnL (fun n a => lost (passOnA n a)) := passOn_wrong "assert_called" (by decide) (w := tell [o 5, o 6]) (d := by decide +kernel)
def ResetFuncL (p : V × V → M V) : Prop := Obeys (fun a => ResetFuncAt a.1 a.2) p
def resetFuncA (a : V × V) : M V := resetFunc a.1 a.2
theorem resetFunc_law : ResetFuncL resetFuncA := obeys fun _ _ _ _ => resetFunc_iff
theorem resetFunc_wrong {p} (w) (d : look mkNs (p (.obj 1, .obj 2) w ab) ≠ look mkNs (resetFuncA (.obj 1, .obj 2) w ab)) : ¬ResetFuncL p := not_obeys (f := resetFuncA) (fun _ _ _ _ => resetFunc_iff) mkNs _ w ab d
/-- Without `not ret is mock`: a mock that returns itself is reset without an end. -/
theorem resetFunc_wrong1 : ¬ResetFuncL (fun a => do
    setAll a.1 a.2 [("method_calls", .calls), ("mock_calls", .calls)]; let _ ← meth a.2 "reset_mock"; let ret ← readP a.1 "return_value"
    if (← isA "_is_instance_mock" [ret]) = true then do let _ ← meth ret "reset_mock"; return .none else return .none) := resetFunc_wrong (by_ [("getattr", o 2), ("_is_instance_mock", yes)]) (d := by decide +kernel)
/-- The mock is not reset. -/
theorem resetFunc_wrong2 : ¬ResetFuncL (fun a => do setAll a.1 a.2 [("method_calls", .calls), ("mock_calls", .calls)]; return .none) := resetFunc_wrong w0 (d := by decide +kernel)
/-- mock_calls stays. -/
theorem resetFunc_wrong3 : ¬ResetFuncL (fun a => do
    setAll a.1 a.2 [("method_calls", .calls)]; let _ ← meth a.2 "reset_mock"; let ret ← readP a.1 "return_value"
    if (← isA "_is_instance_mock" [ret]) = true then (do if ret = a.2 then return .none else do let _ ← meth ret "reset_mock"; return .none) else return .none) := resetFunc_wrong w0 (d := by decide +kernel)

/-! ### _setup_async_mock and wrapper -/
def SetupAsyncL (p : V → M V) : Prop := Obeys SetupAsyncAt p
theorem setupAsync_law : SetupAsyncL setupAsync := obeys fun _ _ _ _ => setupAsync_iff
theorem setupAsync_wrong {p} (w := w0) (d : look mkNs (p (.obj 1) w ab) ≠ look mkNs (setupAsync (.obj 1) w ab)) : ¬SetupAsyncL p := not_obeys (At := SetupAsyncAt) (fun _ _ _ _ => setupAsync_iff) mkNs _ w ab d
/-- `setattr(mock, attribute, wrapper)`: late binding -/
theorem setupAsync_wrong1 : ¬SetupAsyncL (fun m => altered (renamed "partial" fun c => { c with args := [wrapperIn m, st "assert_not_awaited"] }) (setupAsync m)) := setupAsync_wrong (d := by decide +kernel)
/-- One of the asserts is left out. -/
theorem setupAsync_wrong2 : ¬SetupAsyncL (fun m => do setAll m m [("_is_coroutine", .v (cls "asyncio.coroutines._is_coroutine")), ("await_count", .v (.int 0)), ("await_args", .v .none), ("await_args_list", .calls)]; setPartials m awaitNames.dropLast) := setupAsync_wrong (d := by decide +kernel)
theorem setupAsync_wrong3 : ¬SetupAsyncL (fun m => do setAll m m [("_is_coroutine", .v (.bool true)), ("await_count", .v (.int 0)), ("await_args", .v .none), ("await_args_list", .calls)]; setPartials m awaitNames) := setupAsync_wrong (d := by decide +kernel)
abbrev WrapArgs := V × T × List V × Names
def AsyncWrapperL (p : WrapArgs → M V) : Prop := Obeys (fun a => AsyncWrapperAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
def asyncWrapperA (a : WrapArgs) : M V := asyncWrapper a.1 a.2.1 a.2.2.1 a.2.2.2
theorem asyncWrapper_law : AsyncWrapperL asyncWrapperA := obeys fun _ _ _ _ => asyncWrapper_iff
def wrA : WrapArgs := (.obj 1, cs "assert_awaited", [.int 2], [(cs "k", .int 3)])
theorem asyncWrapper_wrong {p} (w := w0) (d : look mkNs (p wrA w ab) ≠ look mkNs (asyncWrapperA wrA w ab)) : ¬AsyncWrapperL p := not_obeys (f := asyncWrapperA) (fun _ _ _ _ => asyncWrapper_iff) mkNs _ w ab d
/-- The attribute of the function itself, which is this wrapper again -/
theorem asyncWrapper_wrong1 : ¬AsyncWrapperL (fun a => do callV (← readN a.1 a.2.1) a.2.2.1 a.2.2.2) := asyncWrapper_wrong (d := by decide +kernel)
theorem asyncWrapper_wrong2 : ¬AsyncWrapperL (fun a => asyncWrapperA (a.1, a.2.1, [], a.2.2.2)) := asyncWrapper_wrong (tell [o 5, o 6, o 7]) (d := by decide +kernel)
theorem asyncWrapper_wrong3 : ¬AsyncWrapperL (fun a => lost (asyncWrapperA a)) := asyncWrapper_wrong (tell [o 5, o 6, o 7]) (d := by decide +kernel)

/-! ### _set_async_signature -/
def SetAsyncSigL (p : AsyncSigArgs → M V) : Prop := Obeys SetAsyncSigAt p
theorem setAsyncSig_law : SetAsyncSigL setAsyncSig := obeys fun _ _ _ _ => setAsyncSig_iff
theorem setAsyncSig_wrong {p} (w) (a : AsyncSigArgs := (.obj 1, .obj 2, none, none)) (d : look mkNs (p a w ab) ≠ look mkNs (setAsyncSig a w ab)) : ¬SetAsyncSigL p := not_obeys (At := SetAsyncSigAt) (fun _ _ _ _ => setAsyncSig_iff) mkNs a w ab d
/-- As _set_signature: the mock itself when there is no signature -/
theorem setAsyncSig_wrong1 : ¬SetAsyncSigL (fun a => tryX (setAsyncSig a) ["TypeError"] fun _ => return a.1) := setAsyncSig_wrong (by_ [("_get_signature_object", .ok .none)]) (d := by decide +kernel)
/-- The function made is no `async def`. -/
theorem setAsyncSig_wrong2 : ¬SetAsyncSigL (fun a => altered (renamed "exec" fun c => { c with args := .str (funSrc (cs "f")) :: c.args.drop 1 }) (setAsyncSig a)) := setAsyncSig_wrong (execW "f" yes) (d := by decide +kernel)
/-- _setup_async_mock is not asked. -/
theorem setAsyncSig_wrong3 : ¬SetAsyncSigL (fun a w s => let r := setAsyncSig a w s; (r.1, { r.2 with log := r.2.log.filter fun c => c.fn ≠ cs "_setup_async_mock" })) := setAsyncSig_wrong (execW "f" yes) (d := by decide +kernel)
/-- is_async_mock is taken for instance. -/
theorem setAsyncSig_wrong4 : ¬SetAsyncSigL (fun a => setAsyncSig (a.1, a.2.1, a.2.2.2, none)) := setAsyncSig_wrong w0 (.obj 1, .obj 2, none, some (.bool true)) (d := by decide +kernel)
/-- A name that is no identifier becomes 'funcopy', as in _set_signature. -/
theorem setAsyncSig_wrong5 : ¬SetAsyncSigL (fun a => altered (renamed "exec" fun c => { c with args := .str (asyncSrc (cs "funcopy")) :: c.args.drop 1 }) (setAsyncSig a)) := setAsyncSig_wrong (execW "<lambda>" no) (d := by decide +kernel)

/-! ### _delegating_property -/
def DelegatingL (p : V → M V) : Prop := Obeys DelegatingAt p
theorem delegating_law : DelegatingL delegating := obeys fun _ _ _ _ => delegating_iff
theorem delegating_wrong {p} (a) (d : look mkNs (p a w0 ab) ≠ look mkNs (delegating a w0 ab)) : ¬DelegatingL p := not_obeys (At := DelegatingAt) (fun _ _ _ _ => delegating_iff) mkNs a w0 ab d
/-- The name is not allowed from then on. -/
theorem delegating_wrong1 : ¬DelegatingL (fun n => match n with | .str t => call "property" [getOfProp t (cs "_mock_" ++ t), setOfProp t (cs "_mock_" ++ t)] | n => delegating n) := delegating_wrong (st "called") (by decide +kernel)
/-- '_mock' for '_mock_' -/
theorem delegating_wrong2 : ¬DelegatingL (fun n => match n with | .str t => do let _ ← call "_allowed_names.add" [n]; call "property" [getOfProp t (cs "_mock" ++ t), setOfProp t (cs "_mock" ++ t)] | n => delegating n) := delegating_wrong (st "called") (by decide +kernel)
/-- A property without a setter -/
theorem delegating_wrong3 : ¬DelegatingL (fun n => altered (renamed "property" fun c => { c with args := c.args.take 1 }) (delegating n)) := delegating_wrong (st "called") (by decide +kernel)
/-- name and the default of _the_name, then self, name=, _the_name= -/
abbrev PropGetArgs := (T × T) × V × Option T × Option T
def PropGetL (p : PropGetArgs → M V) : Prop := Obeys (fun a => PropGetAt a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2) p
def propGetA (a : PropGetArgs) : M V := propGet a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2
theorem propGet_law : PropGetL propGetA := obeys fun _ _ _ _ => propGet_iff
def pnA : T × T := (cs "called", cs "_mock_called")
theorem propGet_wrong {p} (w) (n t : Option T := none) (d : look mkNs (p (pnA, .obj 1, n, t) w ab) ≠ look mkNs (propGetA (pnA, .obj 1, n, t) w ab)) : ¬PropGetL p := not_obeys (f := propGetA) (fun _ _ _ _ => propGet_iff) mkNs _ w ab d
/-- The delegate is not asked. -/
theorem propGet_wrong1 : ¬PropGetL (fun a => do let _ ← readP a.2.1 "_mock_delegate"; readN a.2.1 (dflt a.2.2.2 a.1.2)) := propGet_wrong (tell [o 5, o 6]) (d := by decide +kernel)
/-- `getattr(sig, _the_name)` -/
theorem propGet_wrong2 : ¬PropGetL (fun a => propGetA (a.1, a.2.1, some (dflt a.2.2.2 a.1.2), a.2.2.2)) := propGet_wrong (tell [o 5, o 6]) (d := by decide +kernel)
/-- A delegate that is false is taken for None. -/
theorem propGet_wrong3 : ¬PropGetL (fun a => do let g ← readP a.2.1 "_mock_delegate"; if (← truthM g) = true then readN g (dflt a.2.2.1 a.1.1) else readN a.2.1 (dflt a.2.2.2 a.1.2)) := propGet_wrong (tell [.ok (.int 0), o 6]) (d := by decide +kernel)
/-- A name that is given is not looked at. -/
theorem propGet_wrong4 : ¬PropGetL (fun a => propGetA (a.1, a.2.1, none, none)) := propGet_wrong (tell [.ok .none, o 6]) none (some (cs "x")) (d := by decide +kernel)
abbrev PropSetArgs := (T × T) × (V × V) × Option T × Option T
def PropSetL (p : PropSetArgs → M V) : Prop := Obeys (fun a => PropSetAt a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2) p
def propSetA (a : PropSetArgs) : M V := propSet a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2
theorem propSet_law : PropSetL propSetA := obeys fun _ _ _ _ => propSet_iff
theorem propSet_wrong {p} (w) (d : look mkNs (p (pnA, (.obj 1, .int 7), none, none) w ab) ≠ look mkNs (propSetA (pnA, (.obj 1, .int 7), none, none) w ab)) : ¬PropSetL p := not_obeys (f := propSetA) (fun _ _ _ _ => propSet_iff) mkNs _ w ab d
/-- `setattr(self, _the_name, value)`, which goes through __setattr__ of the mock -/
theorem propSet_wrong1 : ¬PropSetL (fun a => do let g ← readP a.2.1.1 "_mock_delegate"; if g = .none then do let _ ← call "setattr" [a.2.1.1, .str (dflt a.2.2.2 a.1.2), a.2.1.2]; return .none else propSetA a) := propSet_wrong (tell [.ok .none]) (d := by decide +kernel)
/-- Both get the value. -/
theorem propSet_wrong2 : ¬PropSetL (fun a => do let r ← propSetA a; let d ← readP a.2.1.1 "__dict__"; let _ ← call "[]=" [d, .str (dflt a.2.2.2 a.1.2), a.2.1.2]; return r) := propSet_wrong (tell [o 5]) (d := by decide +kernel)
/-- The key is the name without '_mock_'. -/
theorem propSet_wrong3 : ¬PropSetL (fun a => propSetA (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.1 a.1.1))) := propSet_wrong (tell [.ok .none, o 5]) (d := by decide +kernel)

/-! ### What the entries say -/
def FormatHere : Prop := FormatSigL formatSigA
theorem formatHere : FormatHere := formatSig_law
def SetupHere : Prop := SetupFuncL setupFuncA ∧ PassOnL passOnA ∧ ResetFuncL resetFuncA ∧ SetupAsyncL setupAsync ∧ AsyncWrapperL asyncWrapperA ∧ SetAsyncSigL setAsyncSig ∧ ChecksigL fun a => checksig a.1 a.2.1 a.2.2
theorem setupHere : SetupHere := ⟨setupFunc_law, passOn_law, resetFunc_law, setupAsync_law, asyncWrapper_law, setAsyncSig_law, checksig_law⟩
def DelegateHere : Prop := DelegatingL delegating ∧ PropGetL propGetA ∧ PropSetL propSetA
theorem delegateHere : DelegateHere := ⟨delegating_law, propGet_law, propSet_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
