import PyLean.TextLibs.Ut.Calls
import PyLean.TextLibs.Ut.Async

/-! Lib/unittest/mock.py, CPython 3.15.2: AsyncMockMixin (:2292-2484), with its laws. The mock is an object whose attributes and methods are asked; an `await` is a call that gives what the other side gives at the end. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### __init__ (:2292-2323) -/
/-- `o.__dict__[k] = v` -/
def putIn (o : V) (k : String) (v : V) : M V := do let d ← readP o "__dict__"; call "[]=" [d, st k, v]
def PutIn (o : V) (k : String) (v : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := ReadP o "__dict__" w s y fun d s => On (w.ask "[]=" [d, .str (cs k), v] s) y fun _ s => K s
theorem putIn_iff {o n v w s y K} {k : V → S → R V} (h : ∀ v s, K s ↔ y = k v s) : PutIn o n v w s y K ↔ y = Then (putIn o n v w s) k := by
  unfold PutIn putIn; rw [bind_run, then_then]; exact readP_iff fun _ _ => on_iff h
/-- sig is _CODE_SIG: None when the signature of CodeType could not be made. -/
def amInit (o : V) (args : List V) (kw : Names) (sig : V) : M V := do
  let _ ← call "super().__init__" args kw
  let _ ← putIn o "_is_coroutine" (cls "asyncio.coroutines._is_coroutine")
  let _ ← putIn o "_mock_await_count" (.int 0); let _ ← putIn o "_mock_await_args" .none
  let l ← call "_CallList"; let _ ← putIn o "_mock_await_args_list" l
  let c ← (do
    if (← truthM sig) = true then do
      let c ← call "NonCallableMock" [] [(cs "spec_set", cls "_CODE_ATTRS")]
      let _ ← putIn c "_spec_class" (cls "CodeType"); let _ ← putIn c "_spec_signature" sig; return c
    else call "NonCallableMock" [] [(cs "spec_set", cls "CodeType")] : M V)
  let _ ← setV c "co_flags" (.int 140); let _ ← setV c "co_argcount" (.int 0); let _ ← setV c "co_varnames" (V.list [st "args", st "kwargs"])
  let _ ← setV c "co_posonlyargcount" (.int 0); let _ ← setV c "co_kwonlyargcount" (.int 0)
  let _ ← putIn o "__code__" c; let _ ← putIn o "__name__" (st "AsyncMock"); let _ ← putIn o "__defaults__" .nil; let _ ← putIn o "__kwdefaults__" (← newM 0 (.dict .nil)); let _ ← putIn o "__annotations__" .none
  return .none
def AmInitAt (o : V) (args : List V) (kw : Names) (sig : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init__" args s kw) y fun _ s => PutIn o "_is_coroutine" (.meth (cs "asyncio.coroutines._is_coroutine")) w s y fun s =>
  PutIn o "_mock_await_count" (.int 0) w s y fun s => PutIn o "_mock_await_args" .none w s y fun s => On (w.ask "_CallList" [] s) y fun l s => PutIn o "_mock_await_args_list" l w s y fun s =>
  let rest := fun c s => Put c "co_flags" (.int (128 + 4 + 8)) w s y fun s => Put c "co_argcount" (.int 0) w s y fun s => Put c "co_varnames" (.cons (.str (cs "args")) (.cons (.str (cs "kwargs")) .nil)) w s y fun s =>
    Put c "co_posonlyargcount" (.int 0) w s y fun s => Put c "co_kwonlyargcount" (.int 0) w s y fun s => PutIn o "__code__" c w s y fun s => PutIn o "__name__" (.str (cs "AsyncMock")) w s y fun s => PutIn o "__defaults__" .nil w s y fun s =>
    PutIn o "__kwdefaults__" (newV s 0 (.dict .nil)) w s y fun s => PutIn o "__annotations__" .none w s y fun s => y = (.ok .none, s)
  Truth sig w s y fun b s => (b = true → On (w.ask "NonCallableMock" [] s [(cs "spec_set", .meth (cs "_CODE_ATTRS"))]) y fun c s => PutIn c "_spec_class" (.meth (cs "CodeType")) w s y fun s => PutIn c "_spec_signature" sig w s y fun s => rest c s) ∧
    (¬b = true → On (w.ask "NonCallableMock" [] s [(cs "spec_set", .meth (cs "CodeType"))]) y rest)
theorem amInit_iff {o a k g w s y} : AmInitAt o a k g w s y ↔ y = amInit o a k g w s := by
  unfold AmInitAt amInit; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine on_iff fun _ _ => putIn_iff fun _ _ => putIn_iff fun _ _ => putIn_iff fun _ _ => on_iff fun _ _ => putIn_iff fun _ _ => ?_
  refine truth_iff fun _ _ => if_iff (on_iff fun _ _ => putIn_iff fun _ _ => putIn_iff fun _ _ => ?_) (on_iff fun _ _ => ?_)
  all_goals exact put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => putIn_iff fun _ _ => putIn_iff fun _ _ => putIn_iff fun _ _ => putIn_iff fun _ _ => putIn_iff fun _ _ => Iff.rfl

/-! ### _execute_mock_call (:2325-2363): what awaiting it gives -/
def countAwait (o : V) (args : List V) (kw : Names) : M V := do
  let k ← call "_Call" [V.list [V.list args, dictV kw]] [(cs "two", .bool true)]
  let _ ← setV o "await_count" (← plusOne (← readP o "await_count"))
  let _ ← setV o "await_args" k
  meth (← readP o "await_args_list") "append" [k]
def CountAwait (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := On (w.ask "_Call" [.cons (V.list args) (.cons (dictV kw) .nil)] s [(cs "two", .bool true)]) y fun k s =>
  ReadP o "await_count" w s y fun c s => PlusOne c w s y fun c s => Put o "await_count" c w s y fun s => Put o "await_args" k w s y fun s => ReadP o "await_args_list" w s y fun l s => Meth l "append" [k] w s y fun _ s => K s
theorem countAwait_iff {o a b w s y K} {k : V → S → R V} (h : ∀ v s, K s ↔ y = k v s) : CountAwait o a b w s y K ↔ y = Then (countAwait o a b w s) k := by
  unfold CountAwait countAwait; simp only [bind_run, then_then]
  exact on_iff fun _ _ => readP_iff fun _ _ => plusOne_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => meth_iff h
/-- `f(*args, **kwargs)`, and the await of it when iscoroutinefunction(f) -/
def runIt (f : V) (args : List V) (kw : Names) : M V := do if (← isA "iscoroutinefunction" [f]) = true then awaitM (← callV f args kw) else callV f args kw
def RunIt (f : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := IsA "iscoroutinefunction" [f] w s y fun b s => (b = true → Called f args kw w s y fun v s => Awaited v w s y K) ∧ (¬b = true → Called f args kw w s y K)
theorem runIt_iff {f a b w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : RunIt f a b w s y K ↔ y = Then (runIt f a b w s) k := by
  unfold RunIt runIt; simp only [bind_run, ite_run, then_then, then_ite]; exact isA_iff fun _ _ => if_iff (called_iff fun _ _ => awaitM_iff h) (called_iff h)
def effectA (o : V) (args : List V) (kw : Names) : M V := do
  let e ← readP o "side_effect"
  if e = .none then return defaultV
  else if (← isA "_is_exception" [e]) = true then raiseIt e
  else if (← isA "_callable" [e]) = true then runIt e args kw
  else do let r ← tryX (call "next" [e]) ["StopIteration"] fun _ => raise (builtinX "StopAsyncIteration" []); if (← isA "_is_exception" [r]) = true then raiseIt r else return r
def EffectA (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ReadP o "side_effect" w s y fun e s => (e = .none → K (.meth (cs "DEFAULT")) s) ∧ (¬e = .none → IsA "_is_exception" [e] w s y fun b s =>
  (b = true → ∀ x, RaisedIt e w s x → On x y K) ∧ (¬b = true → IsA "_callable" [e] w s y fun b s => (b = true → RunIt e args kw w s y K) ∧
    (¬b = true → Or (w.ask "next" [e] s) ["StopIteration"] y (fun _ s => y = (.error (builtinX "StopAsyncIteration" []), s)) fun r s => IsA "_is_exception" [r] w s y fun b s => (b = true → ∀ x, RaisedIt r w s x → On x y K) ∧ (¬b = true → K r s))))
theorem effectA_iff {o a b w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : EffectA o a b w s y K ↔ y = Then (effectA o a b w s) k := by
  unfold EffectA effectA; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, try_run, then_else, raise_run, then_error]
  have r : ∀ e s, (∀ x, RaisedIt e w s x → On x y K) ↔ y = Then (raiseIt e w s) k := fun e s => (one_iff fun _ => raisedIt_iff).trans (on_iff h)
  exact readP_iff fun _ _ => if_iff (h _ _) (isA_iff fun _ _ => if_iff (r _ _) (isA_iff fun _ _ => if_iff (runIt_iff h) (or_iff (fun _ _ => Iff.rfl) fun _ _ => isA_iff fun _ _ => if_iff (r _ _) (h _ _))))
/-- The body, before the coroutine makes a RuntimeError of a StopIteration -/
def awaitBody (o : V) (args : List V) (kw : Names) : M V := do
  let _ ← countAwait o args kw
  let r ← effectA o args kw
  if r ≠ defaultV then return r else do
  let v ← readP o "_mock_return_value"
  if v ≠ defaultV then readP o "return_value" else do
  let x ← readP o "_mock_wraps"
  if x ≠ .none then do
    let c ← isA "iscoroutinefunction" [← readP o "_mock_wraps"]
    let f ← readP o "_mock_wraps"
    if c = true then awaitM (← callV f args kw) else callV f args kw
  else readP o "return_value"
def AwaitBody (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := CountAwait o args kw w s y fun s => EffectA o args kw w s y fun r s =>
  (r ≠ .meth (cs "DEFAULT") → y = (.ok r, s)) ∧ (¬r ≠ .meth (cs "DEFAULT") → ReadP o "_mock_return_value" w s y fun v s => (v ≠ .meth (cs "DEFAULT") → ReadP o "return_value" w s y fun v s => y = (.ok v, s)) ∧ (¬v ≠ .meth (cs "DEFAULT") →
    ReadP o "_mock_wraps" w s y fun x s => (x ≠ .none → ReadP o "_mock_wraps" w s y fun x s => IsA "iscoroutinefunction" [x] w s y fun b s => ReadP o "_mock_wraps" w s y fun f s =>
        (b = true → Called f args kw w s y fun v s => Awaited v w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → Called f args kw w s y fun v s => y = (.ok v, s))) ∧
      (¬x ≠ .none → ReadP o "return_value" w s y fun v s => y = (.ok v, s))))
theorem awaited_last {v w s} {y : R V} : (Awaited v w s y fun v s => y = (.ok v, s)) ↔ y = awaitM v w s := by
  have := awaitM_iff (v := v) (w := w) (s := s) (y := y) (K := fun v s => y = (.ok v, s)) (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl
  rwa [then_pure] at this
theorem awaitBody_iff {o a k w s y} : AwaitBody o a k w s y ↔ y = awaitBody o a k w s := by
  unfold AwaitBody awaitBody; simp only [bind_run, ite_run, pure_run]
  exact countAwait_iff fun _ _ => effectA_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => if_iff readP_last (readP_iff fun _ _ => if_iff (readP_iff fun _ _ => isA_iff fun _ _ => readP_iff fun _ _ => if_iff (called_iff fun _ _ => awaited_last) called_end) readP_last))
def coroStop (r : R V) : R V := match r with | (.error e, s) => if e.is "StopIteration" = true then (.error (builtinX "RuntimeError" [] (cs "coroutine raised StopIteration")), s) else (.error e, s) | r => r
def CoroStop (r y : R V) : Prop := (∀ e s, r = (.error e, s) → (e.is "StopIteration" = true → y = (.error (builtinX "RuntimeError" [] (cs "coroutine raised StopIteration")), s)) ∧ (¬e.is "StopIteration" = true → y = r)) ∧ (∀ v s, r = (.ok v, s) → y = r)
theorem coroStop_iff {r y} : CoroStop r y ↔ y = coroStop r := by
  unfold CoroStop coroStop; rcases r with ⟨e | v, s⟩
  · refine Iff.trans ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩ ?_
    exact if_iff Iff.rfl Iff.rfl
  · exact ⟨fun l => l.2 v s rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ _ => l⟩⟩
def execCoro (o : V) (args : List V) (kw : Names) : M V := fun w s => coroStop (awaitBody o args kw w s)
def ExecCoroAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ∀ r, AwaitBody o args kw w s r → CoroStop r y
theorem execCoro_iff {o a k w s y} : ExecCoroAt o a k w s y ↔ y = execCoro o a k w s := (one_iff fun _ => awaitBody_iff).trans coroStop_iff

/-! ### The asserts (:2365-2475), reset_mock (:2477-2484) -/
/-- f"Expected {self._mock_name or 'mock'} ... Awaited {self.await_count} times." -/
def awaitedX (b : String) (o : V) : M V := do
  let n ← shown (← mockName o); let c ← shown (← readP o "await_count")
  raise (failT (cs "Expected " ++ (n ++ (cs b ++ (cs " Awaited " ++ (c ++ cs " times."))))))
def AwaitedX (b : String) (o : V) (w : World) (s : S) (y : R V) : Prop := MockName o w s y fun n s => Shown n w s y fun n s => ReadP o "await_count" w s y fun c s => Shown c w s y fun c s =>
  y = (.error (builtinX "AssertionError" [] (cs "Expected " ++ (n ++ (cs b ++ (cs " Awaited " ++ (c ++ cs " times.")))))), s)
theorem awaitedX_iff {b o w s y} : AwaitedX b o w s y ↔ y = awaitedX b o w s := by
  unfold AwaitedX awaitedX; simp only [bind_run]; exact mockName_iff fun _ _ => shown_iff fun _ _ => readP_iff fun _ _ => shown_iff fun _ _ => Iff.rfl
def awaitedOne (o : V) : M V := do
  if (← isNum (← readP o "await_count") 0) = true then do raise (failT (cs "Expected " ++ ((← shown (← mockName o)) ++ cs " to have been awaited."))) else return .none
def AwaitedOneAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "await_count" w s y fun c s => IsNumb c 0 w s y fun b s =>
  (b = true → MockName o w s y fun n s => Shown n w s y fun t s => y = (.error (builtinX "AssertionError" [] (cs "Expected " ++ (t ++ cs " to have been awaited."))), s)) ∧ (¬b = true → y = (.ok .none, s))
theorem awaitedOne_iff {o w s y} : AwaitedOneAt o w s y ↔ y = awaitedOne o w s := by
  unfold AwaitedOneAt awaitedOne; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => isNumb_iff fun _ _ => if_iff (mockName_iff fun _ _ => shown_iff fun _ _ => Iff.rfl) Iff.rfl
def awaitedOnce (o : V) : M V := do if (← isNum (← readP o "await_count") 1) = true then return .none else awaitedX " to have been awaited once." o
def AwaitedOnceAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "await_count" w s y fun c s => IsNumb c 1 w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → AwaitedX " to have been awaited once." o w s y)
theorem awaitedOnce_iff {o w s y} : AwaitedOnceAt o w s y ↔ y = awaitedOnce o w s := by unfold AwaitedOnceAt awaitedOnce; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => isNumb_iff fun _ _ => if_iff Iff.rfl awaitedX_iff
def notAwaited (o : V) : M V := do if (← truthM (← neM (← readP o "await_count") (.int 0))) = true then awaitedX " to not have been awaited." o else return .none
def NotAwaitedAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "await_count" w s y fun c s => NotSame c (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → AwaitedX " to not have been awaited." o w s y) ∧ (¬b = true → y = (.ok .none, s))
theorem notAwaited_iff {o w s y} : NotAwaitedAt o w s y ↔ y = notAwaited o w s := by unfold NotAwaitedAt notAwaited; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff awaitedX_iff Iff.rfl
def awaitedOnceWith (o : V) (args : List V) (kw : Names) : M V := do if (← isNum (← readP o "await_count") 1) = true then methK o "assert_awaited_with" args kw else awaitedX " to have been awaited once." o
def AwaitedOnceWithAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "await_count" w s y fun c s => IsNumb c 1 w s y fun b s =>
  (b = true → MethK o "assert_awaited_with" args kw w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → AwaitedX " to have been awaited once." o w s y)
theorem awaitedOnceWith_iff {o a k w s y} : AwaitedOnceWithAt o a k w s y ↔ y = awaitedOnceWith o a k w s := by unfold AwaitedOnceWithAt awaitedOnceWith; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => isNumb_iff fun _ _ => if_iff passOn_iff awaitedX_iff
def awaitedWith (o : V) (args : List V) (kw : Names) : M V := do
  if (← readP o "await_args") = .none then do
    let t ← shown (← meth o "_format_mock_call_signature" [V.list args, dictV kw])
    raise (failT (cs "Expected await: " ++ (t ++ cs "\nNot awaited")))
  else do
    let e ← expectedOf o args kw
    let f ← readP o "_call_matcher"
    let a ← callV f [← readP o "await_args"]
    if (← truthM (← neM a e)) = true then do
      let c ← causeOf e
      let t ← text (← methK o "_format_mock_failure_message" [V.list args, dictV kw] [(cs "action", st "await")])
      raiseFrom t c
    else return .none
def AwaitedWithAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "await_args" w s y fun c s =>
  (c = .none → Meth o "_format_mock_call_signature" [V.list args, dictV kw] w s y fun t s => Shown t w s y fun t s => y = (.error (builtinX "AssertionError" [] (cs "Expected await: " ++ (t ++ cs "\nNot awaited"))), s)) ∧
  (¬c = .none → ExpectedOf o args kw w s y fun e s => ReadP o "_call_matcher" w s y fun f s => ReadP o "await_args" w s y fun c s => Called f [c] [] w s y fun a s => NotSame a e w s y fun b s => Truth b w s y fun b s =>
    (b = true → CauseOf e w s y fun c s => MethK o "_format_mock_failure_message" [V.list args, dictV kw] [(cs "action", .str (cs "await"))] w s y fun t s => IsText t s y fun t => RaisedFrom t c s y) ∧ (¬b = true → y = (.ok .none, s)))
theorem awaitedWith_iff {o a k w s y} : AwaitedWithAt o a k w s y ↔ y = awaitedWith o a k w s := by
  unfold AwaitedWithAt awaitedWith; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => if_iff (meth_iff fun _ _ => shown_iff fun _ _ => Iff.rfl) (expectedOf_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ =>
    if_iff (causeOf_iff fun _ _ => methK_iff fun _ _ => isText_iff fun _ => raisedFrom_iff) Iff.rfl)
def anyAwaited (o : V) (args : List V) (kw : Names) : M V := do
  let e ← expectedOf o args kw
  let c ← causeOf e
  let a ← matchAll o (← iterM (← readP o "await_args_list"))
  let bad ← (do if (← truthM c) = true then return true else do let l ← call "_AnyComparer" [listV a]; return !(← isA "in" [e, l]) : M Bool)
  if bad = true then do
    let t ← oneS (← meth o "_format_mock_call_signature" [V.list args, dictV kw])
    raiseFrom (t ++ cs " await not found") c
  else return .none
def AnyAwaitedAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ExpectedOf o args kw w s y fun e s => CauseOf e w s y fun c s => ReadP o "await_args_list" w s y fun l s => Iter l w s y fun l s => MatchAll o w y l (fun a s =>
  let fail := fun s => Meth o "_format_mock_call_signature" [V.list args, dictV kw] w s y fun t s => OneS t w s y fun t s => RaisedFrom (t ++ cs " await not found") c s y
  Truth c w s y fun b s => (b = true → fail s) ∧ (¬b = true → On (w.ask "_AnyComparer" [listV a] s) y fun l s => IsA "in" [e, l] w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → fail s))) s
theorem anyAwaited_iff {o a k w s y} : AnyAwaitedAt o a k w s y ↔ y = anyAwaited o a k w s := by
  unfold AnyAwaitedAt anyAwaited; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, if_true]
  have fail : ∀ c s, (Meth o "_format_mock_call_signature" [V.list a, dictV k] w s y fun t s => OneS t w s y fun t s => RaisedFrom (t ++ cs " await not found") c s y) ↔
    y = Then (meth o "_format_mock_call_signature" [V.list a, dictV k] w s) fun t s => Then (oneS t w s) fun t s => raiseFrom (t ++ cs " await not found") c w s := fun c s => meth_iff fun _ _ => oneS_iff fun _ _ => raisedFrom_iff
  refine expectedOf_iff fun _ _ => causeOf_iff fun c _ => readP_iff fun _ _ => iter_iff fun _ _ => matchAll_iff fun _ _ => truth_iff fun _ _ => if_iff (fail _ _) (on_iff fun _ _ => isA_iff fun b s => ?_)
  cases b
  · exact Iff.trans ⟨fun l => l.2 (by decide), fun l => ⟨fun q => (by cases q), fun _ => l⟩⟩ (fail c s)
  · exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd rfl q⟩⟩
def awaitOrderX (o calls : V) (e : List V) (c : V) : M V := do
  let p ← (do if c = .none then return cs "Awaits not found." else do let l ← reprs (← causes e); return cs "Error processing expected awaits.\nErrors: " ++ listText' l : M T)
  let x ← shown (← call "_CallList" [calls])
  let z ← shown (← readP o "await_args_list")
  raiseFrom (p ++ (cs "\nExpected: " ++ (x ++ (cs "\nActual: " ++ z)))) c
def AwaitOrderX (o calls : V) (e : List V) (c : V) (w : World) (s : S) (y : R V) : Prop :=
  let rest := fun (p : T) s => On (w.ask "_CallList" [calls] s) y fun x s => Shown x w s y fun x s => ReadP o "await_args_list" w s y fun z s => Shown z w s y fun z s =>
    RaisedFrom (p ++ (cs "\nExpected: " ++ (x ++ (cs "\nActual: " ++ z)))) c s y
  (c = .none → rest (cs "Awaits not found.") s) ∧ (¬c = .none → Causes w y e (fun l s => Reprs w y l (fun l s => rest (cs "Error processing expected awaits.\nErrors: " ++ (cs "[" ++ (commas l ++ cs "]"))) s) s) s)
theorem awaitOrderX_iff {o k e c w s y} : AwaitOrderX o k e c w s y ↔ y = awaitOrderX o k e c w s := by
  unfold AwaitOrderX awaitOrderX; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (on_iff fun _ _ => shown_iff fun _ _ => readP_iff fun _ _ => shown_iff fun _ _ => raisedFrom_iff)
    (causes_iff fun _ _ => reprs_iff fun _ _ => on_iff fun _ _ => shown_iff fun _ _ => readP_iff fun _ _ => shown_iff fun _ _ => raisedFrom_iff)
def hasAwaits (o calls : V) (anyOrder : Option V) : M V := do
  let e ← matchAll o (← iterM calls)
  let c ← firstExc e
  let l ← matchGen o (← iterM (← readP o "await_args_list"))
  let all ← call "_CallList" [listV l]
  if (← truthM (dflt anyOrder (.bool false))) = true then do
    let r ← missing e [] (← iterM all)
    if r.1 = [] then return .none else do let a ← reprs r.1; raiseFrom (tupleText a ++ cs " not all found in await list") c
  else do if (← isA "in" [listV e, all]) = true then return .none else awaitOrderX o calls e c
def HasAwaitsAt (o calls : V) (anyOrder : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg anyOrder (.bool false) g → Iter calls w s y fun l s => MatchAll o w y l (fun e s => FirstExc w y (fun c s =>
  ReadP o "await_args_list" w s y fun m s => Iter m w s y fun m s => MatchGen o w y m (fun l s => On (w.ask "_CallList" [listV l] s) y fun all s => Truth g w s y fun b s =>
    (b = true → Iter all w s y fun q s => Missing w y (fun nf _ s => (nf = [] → y = (.ok .none, s)) ∧ (¬nf = [] → Reprs w y nf (fun a s => ∀ t, TupleText a t → RaisedFrom (t ++ cs " not all found in await list") c s y) s)) e [] q s) ∧
    (¬b = true → IsA "in" [listV e, all] w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → AwaitOrderX o calls e c w s y))) s) e s) s
theorem hasAwaits_iff {o k g w s y} : HasAwaitsAt o k g w s y ↔ y = hasAwaits o k g w s := by
  unfold HasAwaitsAt hasAwaits; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]
  refine iter_iff fun _ _ => matchAll_iff fun _ _ => firstExc_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => matchGen_iff fun _ _ => on_iff fun _ _ => truth_iff fun _ _ =>
    if_iff (iter_iff fun _ _ => missing_iff fun _ _ _ => if_iff Iff.rfl (reprs_iff fun _ _ => ?_)) (isA_iff fun _ _ => if_iff Iff.rfl awaitOrderX_iff)
  rw [one_iff fun _ => tupleText_iff]; exact raisedFrom_iff
def resetAwaits (o : V) (args : List V) (kw : Names) : M V := do
  let _ ← call "super().reset_mock" args kw
  let _ ← setV o "await_count" (.int 0); let _ ← setV o "await_args" .none
  let l ← call "_CallList"
  let _ ← setV o "await_args_list" l
  return .none
def ResetAwaitsAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().reset_mock" args s kw) y fun _ s => Put o "await_count" (.int 0) w s y fun s => Put o "await_args" .none w s y fun s =>
  On (w.ask "_CallList" [] s) y fun l s => Put o "await_args_list" l w s y fun s => y = (.ok .none, s)
theorem resetAwaits_iff {o a k w s y} : ResetAwaitsAt o a k w s y ↔ y = resetAwaits o a k w s := by
  unfold ResetAwaitsAt resetAwaits; simp only [bind_run, pure_run]; exact on_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => on_iff fun _ _ => putNone
end PyLean.TextLibs.Pdb.Out.Dt.Ut
