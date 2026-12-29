import PyLean.TextLibs.Ut.Mock

/-! Lib/unittest/mock.py, CPython 3.15.2: _set_async_signature, _setup_func and _setup_async_mock (:211-307), _delegating_property (:355-370) and _format_call_signature (:2546-2560), with their laws. A function that is made inside another one is written with what it keeps. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _format_call_signature (:2546-2560) -/
/-- `t % d` for a text d; used says whether a `%s` has taken it, n is the place in t. -/
def ahead (a : T) : Except X T → Except X T | .ok r => .ok (a ++ r) | .error e => .error e
def pct (d : T) : Bool → Nat → T → Except X T
  | used, _, [] => if used = true then .ok [] else .error (typeX (cs "not all arguments converted during string formatting (required 0, got 1)"))
  | used, n, c :: r => if c = 37 then match r with
      | [] => .error (valueX (cs "stray % at position " ++ cs (toString n)))
      | e :: r => if e = 37 then ahead [37] (pct d used (n + 2) r) else if e = 115 then (if used = true then .error (typeX (cs "not enough arguments for format string (got 1)")) else ahead d (pct d true (n + 2) r))
        else if e = 40 then .error (typeX (cs "format requires a mapping, not str")) else .error badShape
    else ahead [c] (pct d used (n + 1) r)
/-- %% is one %, the first %s is the text d, a second one has no argument, and %( asks for a dict; other conversions are outside. -/
inductive Pct (d : T) : Bool → Nat → T → Except X T → Prop
  | all {n} : Pct d true n [] (.ok [])
  | none_ {n} : Pct d false n [] (.error (builtinX "TypeError" [] (cs "not all arguments converted during string formatting (required 0, got 1)")))
  | stray {b n} : Pct d b n [37] (.error (builtinX "ValueError" [] (cs "stray % at position " ++ cs (toString n))))
  | percent {b n r x} : Pct d b (n + 2) r x → Pct d b n (37 :: 37 :: r) (ahead (cs "%") x)
  | text {n r x} : Pct d true (n + 2) r x → Pct d false n (37 :: 115 :: r) (ahead d x)
  | few {n r} : Pct d true n (37 :: 115 :: r) (.error (builtinX "TypeError" [] (cs "not enough arguments for format string (got 1)")))
  | mapping {b n r} : Pct d b n (37 :: 40 :: r) (.error (builtinX "TypeError" [] (cs "format requires a mapping, not str")))
  | other {b n c r} : c ≠ 37 → c ≠ 115 → c ≠ 40 → Pct d b n (37 :: c :: r) (.error badShape)
  | char {b n c r x} : c ≠ 37 → Pct d b (n + 1) r x → Pct d b n (c :: r) (ahead [c] x)
theorem pct_ok {d} : ∀ {b n t}, Pct d b n t (pct d b n t)
  | b, n, [] => by unfold pct; cases b <;> simp <;> constructor
  | b, n, [c] => by
    unfold pct
    by_cases h : c = 37
    · subst h; simp only [↓reduceIte]; exact .stray
    · rw [if_neg h]; exact .char h pct_ok
  | b, n, c :: e :: r => by
    unfold pct
    by_cases h : c = 37
    · subst h; simp only [↓reduceIte]
      by_cases h1 : e = 37
      · subst h1; rw [if_pos rfl]; exact .percent pct_ok
      · rw [if_neg h1]
        by_cases h2 : e = 115
        · subst h2; rw [if_pos rfl]; cases b
          · exact .text pct_ok
          · exact .few
        · rw [if_neg h2]
          by_cases h3 : e = 40
          · subst h3; rw [if_pos rfl]; exact .mapping
          · rw [if_neg h3]; exact .other h1 h2 h3
    · rw [if_neg h]; exact .char h pct_ok
theorem pct_one {d b n t x} (h : Pct d b n t x) : x = pct d b n t := by
  induction h with
  | percent _ ih => rw [ih]; conv => rhs; unfold pct
                    rfl
  | text _ ih => rw [ih]; conv => rhs; unfold pct
                 rfl
  | other h1 h2 h3 => unfold pct; simp [h1, h2, h3]
  | char h1 _ ih => rw [ih]; conv => rhs; unfold pct
                    rw [if_neg h1]
  | _ => unfold pct; first | rfl | simp [typeX, valueX]
theorem pct_iff {d b n t x} : Pct d b n t x ↔ x = pct d b n t := ⟨pct_one, fun h => h ▸ pct_ok⟩
def commas (l : List T) : T := List.intercalate (cs ", ") l
/-- What `kwargs.items()` gives: the pairs of a dict; an object is asked. -/
def rowsOf (k : V) : M (List V) := match zeroOf k with
  | .pairs l => return l.map fun p => V.list [p.1, p.2]
  | .seq kind _ => if plain k = true then raise (noAttrOf k "items") else raise (builtinX "AttributeError" [] (cs "'" ++ (cs kind ++ cs "' object has no attribute 'items'")))
  | .other => do iterM (← meth k "items")
def RowsOf {β : Type} (k : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := match zeroOf k with
  | .pairs l => K (l.map fun p => .cons p.1 (.cons p.2 .nil)) s
  | .seq kind _ => (plain k = true → y = (.error (noAttrOf k "items"), s)) ∧ (¬plain k = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (cs kind ++ cs "' object has no attribute 'items'"))), s))
  | .other => Meth k "items" [] w s y fun v s => Iter v w s y K
theorem rowsOf_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ l s, K l s ↔ y = k l s) : RowsOf v w s y K ↔ y = Then (rowsOf v w s) k := by
  unfold RowsOf rowsOf; cases zeroOf v with
  | pairs l => exact h _ _
  | seq k l => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
  | other => dsimp only; rw [bind_run, then_then]; exact meth_iff fun _ _ => iter_iff h
/-- `'%s=%r' % (key, value)` of each row -/
def rowTexts : List V → M (List T) | [] => return [] | r :: l => do let (a, b) ← unpackTwo r; let a ← strM a; let b ← reprM b; return (a ++ (cs "=" ++ b)) :: (← rowTexts l)
def RowTexts {β : Type} (w : World) (y : R β) : List V → (List T → S → Prop) → S → Prop
  | [], K, s => K [] s
  | r :: l, K, s => UnpackTwo r w s y fun a b s => Str a w s y fun a s => Repr b w s y fun b s => RowTexts w y l (fun r s => K ((a ++ (cs "=" ++ b)) :: r) s) s
theorem rowTexts_iff {β : Type} {w} {y : R β} : ∀ {l K} {k : List T → S → R β} {s}, (∀ v s, K v s ↔ y = k v s) → (RowTexts w y l K s ↔ y = Then (rowTexts l w s) k)
  | [], _, _, _, h => h _ _
  | r :: l, _, _, _, h => by unfold RowTexts rowTexts; simp only [bind_run, then_then, pure_run, then_ok]; exact unpackTwo_iff fun _ _ _ => str_iff fun _ _ => repr_iff fun _ _ => rowTexts_iff fun _ _ => h _ _
/-- `if args_string: ... if kwargs_string: ...` -/
def both (a k : T) : T := if k = [] then a else if a = [] then k else a ++ (cs ", " ++ k)
def formatSig (name args kwargs : V) : M V := do
  let t ← oneS name
  let a ← reprs (← iterM args)
  let k ← rowTexts (← rowsOf kwargs)
  fun _ s => match pct (both (commas a) (commas k)) false 0 (t ++ cs "(%s)") with | .ok r => (.ok (.str r), s) | .error e => (.error e, s)
/-- The two parts with ', ' between them when both have something in them, in the place of the %s behind the name; the name stands in the format too. -/
def FormatSigAt (name args kwargs : V) (w : World) (s : S) (y : R V) : Prop := OneS name w s y fun t s => Iter args w s y fun l s => Reprs w y l (fun a s => RowsOf kwargs w s y fun r s => RowTexts w y r (fun k s =>
  ∀ f, (commas k = [] → f = commas a) → (commas a = [] → f = commas k) → (commas a ≠ [] → commas k ≠ [] → f = commas a ++ (cs ", " ++ commas k)) →
    ∀ x, Pct f false 0 (t ++ cs "(%s)") x → (∀ r, x = .ok r → y = (.ok (.str r), s)) ∧ (∀ e, x = .error e → y = (.error e, s))) s) s
theorem formatSig_iff {n a k w s y} : FormatSigAt n a k w s y ↔ y = formatSig n a k w s := by
  unfold FormatSigAt formatSig; simp only [bind_run]
  refine oneS_iff fun t _ => iter_iff fun _ _ => reprs_iff fun a _ => rowsOf_iff fun _ _ => rowTexts_iff fun k s => ?_
  have e : ∀ f, ((commas k = [] → f = commas a) ∧ (commas a = [] → f = commas k) ∧ (commas a ≠ [] → commas k ≠ [] → f = commas a ++ (cs ", " ++ commas k))) ↔ f = both (commas a) (commas k) := fun f => by
    unfold both; by_cases hk : commas k = [] <;> by_cases ha : commas a = [] <;> simp [hk, ha]
  refine Iff.trans ⟨fun l f h => l f h.1 h.2.1 h.2.2, fun l f a b c => l f ⟨a, b, c⟩⟩ ((one_iff e).trans ((one_iff fun _ => pct_iff).trans ?_))
  cases pct (both (commas a) (commas k)) false 0 (t ++ cs "(%s)") with
  | ok r => exact ⟨fun l => l.1 r rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun _ q => by cases q⟩⟩
  | error r => exact ⟨fun l => l.2 r rfl, fun l => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact l⟩⟩

/-! ### _setup_func (:234-280) -/
/-- What an attribute is set to: a value, a new _CallList(), or an attribute of the mock -/
inductive Src | v (x : V) | calls | from_ (n : String)
def srcM (m : V) : Src → M V | .v x => return x | .calls => call "_CallList" | .from_ n => readP m n
def SrcAt {β : Type} (m : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Src → Prop | .v x => K x s | .calls => On (w.ask "_CallList" [] s) y K | .from_ n => ReadP m n w s y K
theorem src_iff {β : Type} {m w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ x, SrcAt m w s y K x ↔ y = Then (srcM m x w s) k
  | .v _ => h _ _ | .calls => on_iff h | .from_ _ => readP_iff h
/-- `o.n = x` for each of them, in this order; the value comes before the setting. -/
def setAll (o m : V) : List (String × Src) → M Unit | [] => return () | x :: l => do let v ← srcM m x.2; let _ ← setV o x.1 v; setAll o m l
def SetAll {β : Type} (o m : V) (w : World) (y : R β) (K : S → Prop) : List (String × Src) → S → Prop | [], s => K s | x :: l, s => SrcAt m w s y (fun v s => Put o x.1 v w s y (SetAll o m w y K l)) x.2
theorem setAll_iff {β : Type} {o m w} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l s}, SetAll o m w y K l s ↔ y = Then (setAll o m l w s) k
  | [], _ => h _
  | x :: l, _ => by unfold SetAll setAll; simp only [bind_run, then_then]; exact src_iff (fun _ _ => put_iff fun _ _ => setAll_iff h) _
/-- One of the functions of _setup_func, with the mock that it keeps -/
def passOf (n : String) (mock : V) : V := V.list [cls ("_setup_func.<locals>." ++ n), mock]
def resetOf (f mock : V) : V := V.list [cls "_setup_func.<locals>.reset_mock", f, mock]
def setupTable (f mock sig : V) : List (String × Src) :=
  [("mock", .v mock), ("called", .v (.bool false)), ("call_count", .v (.int 0)), ("call_args", .v .none), ("call_args_list", .calls), ("method_calls", .calls), ("mock_calls", .calls)] ++
  ["return_value", "side_effect", "_mock_children"].map (fun n => (n, .from_ n)) ++ ["assert_called_with", "assert_called_once_with", "assert_has_calls", "assert_any_call"].map (fun n => (n, .v (passOf n mock))) ++
  [("reset_mock", .v (resetOf f mock))] ++ ["assert_called", "assert_not_called", "assert_called_once"].map (fun n => (n, .v (passOf n mock))) ++ [("__signature__", .v sig)]
def setupFunc (f mock sig : V) : M V := do setAll f mock (setupTable f mock sig); let _ ← setV mock "_mock_delegate" f; return .none
def SetupFuncAt (f mock sig : V) (w : World) (s : S) (y : R V) : Prop :=
  let pass := fun n => (n, Src.v (V.list [.meth (cs ("_setup_func.<locals>." ++ n)), mock]))
  SetAll f mock w y (fun s => Put mock "_mock_delegate" f w s y fun s => y = (.ok .none, s))
    [("mock", .v mock), ("called", .v (.bool false)), ("call_count", .v (.int 0)), ("call_args", .v .none), ("call_args_list", .calls), ("method_calls", .calls), ("mock_calls", .calls),
      ("return_value", .from_ "return_value"), ("side_effect", .from_ "side_effect"), ("_mock_children", .from_ "_mock_children"),
      pass "assert_called_with", pass "assert_called_once_with", pass "assert_has_calls", pass "assert_any_call", ("reset_mock", .v (V.list [.meth (cs "_setup_func.<locals>.reset_mock"), f, mock])),
      pass "assert_called", pass "assert_not_called", pass "assert_called_once", ("__signature__", .v sig)] s
theorem setupFunc_iff {f m g w s y} : SetupFuncAt f m g w s y ↔ y = setupFunc f m g w s := by
  unfold SetupFuncAt setupFunc; simp only [bind_run, pure_run]; refine setAll_iff fun _ => ?_; exact put_iff fun _ _ => Iff.rfl
/-- `def n(*args, **kwargs): return mock.n(*args, **kwargs)` -/
def passOn (n : String) (mock : V) (args : List V) (kw : Names) : M V := methK mock n args kw
def PassOnAt (n : String) (mock : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := MethK mock n args kw w s y fun v s => y = (.ok v, s)
theorem passOn_iff {n m a k w s y} : PassOnAt n m a k w s y ↔ y = passOn n m a k w s := by
  have := methK_iff (o := m) (n := n) (a := a) (b := k) (w := w) (s := s) (y := y) (K := fun v s => y = (.ok v, s)) (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl
  rwa [then_pure] at this
/-- reset_mock() of the function that stands for the mock -/
def resetFunc (f mock : V) : M V := do
  setAll f mock [("method_calls", .calls), ("mock_calls", .calls)]
  let _ ← meth mock "reset_mock"
  let ret ← readP f "return_value"
  if (← isA "_is_instance_mock" [ret]) = true then (do if ret = mock then return .none else do let _ ← meth ret "reset_mock"; return .none) else return .none
def ResetFuncAt (f mock : V) (w : World) (s : S) (y : R V) : Prop := SetAll f mock w y (fun s => Meth mock "reset_mock" [] w s y fun _ s => ReadP f "return_value" w s y fun ret s => IsA "_is_instance_mock" [ret] w s y fun b s =>
  (b = true → (ret = mock → y = (.ok .none, s)) ∧ (¬ret = mock → Meth ret "reset_mock" [] w s y fun _ s => y = (.ok .none, s))) ∧ (¬b = true → y = (.ok .none, s))) [("method_calls", .calls), ("mock_calls", .calls)] s
theorem resetFunc_iff {f m w s y} : ResetFuncAt f m w s y ↔ y = resetFunc f m w s := by
  unfold ResetFuncAt resetFunc; simp only [bind_run, ite_run, pure_run]
  exact setAll_iff fun _ => meth_iff fun _ _ => readP_iff fun _ _ => isA_iff fun _ _ => if_iff (if_iff Iff.rfl (meth_iff fun _ _ => Iff.rfl)) Iff.rfl

/-! ### _setup_async_mock (:283-307) -/
def awaitNames : List String := ["assert_awaited", "assert_awaited_once", "assert_awaited_with", "assert_awaited_once_with", "assert_any_await", "assert_has_awaits", "assert_not_awaited"]
def wrapperIn (mock : V) : V := V.list [cls "_setup_async_mock.<locals>.wrapper", mock]
def setPartials (mock : V) : List String → M V | [] => return .none | n :: l => do let p ← call "partial" [wrapperIn mock, st n]; let _ ← setV mock n p; setPartials mock l
def SetPartials (mock : V) (w : World) (y : R V) : List String → S → Prop
  | [], s => y = (.ok .none, s)
  | n :: l, s => On (w.ask "partial" [V.list [.meth (cs "_setup_async_mock.<locals>.wrapper"), mock], .str (cs n)] s) y fun p s => Put mock n p w s y (SetPartials mock w y l)
theorem setPartials_iff {m w y} : ∀ {l s}, SetPartials m w y l s ↔ y = setPartials m l w s
  | [], _ => Iff.rfl
  | n :: l, _ => by unfold SetPartials setPartials; simp only [bind_run]; exact on_iff fun _ _ => put_iff fun _ _ => setPartials_iff
def setupAsync (mock : V) : M V := do
  setAll mock mock [("_is_coroutine", .v (cls "asyncio.coroutines._is_coroutine")), ("await_count", .v (.int 0)), ("await_args", .v .none), ("await_args_list", .calls)]
  setPartials mock awaitNames
def SetupAsyncAt (mock : V) (w : World) (s : S) (y : R V) : Prop := SetAll mock mock w y (SetPartials mock w y ["assert_awaited", "assert_awaited_once", "assert_awaited_with", "assert_awaited_once_with", "assert_any_await", "assert_has_awaits", "assert_not_awaited"])
  [("_is_coroutine", .v (.meth (cs "asyncio.coroutines._is_coroutine"))), ("await_count", .v (.int 0)), ("await_args", .v .none), ("await_args_list", .calls)] s
theorem setupAsync_iff {m w s y} : SetupAsyncAt m w s y ↔ y = setupAsync m w s := by unfold SetupAsyncAt setupAsync; rw [bind_run]; exact setAll_iff fun _ => setPartials_iff
/-- wrapper(attr, /, *args, **kwargs): the attribute is looked up when it is called. -/
def asyncWrapper (mock : V) (attr : T) (args : List V) (kw : Names) : M V := do let f ← readN (← readP mock "mock") attr; callV f args kw
def AsyncWrapperAt (mock : V) (attr : T) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ReadP mock "mock" w s y fun m s => ReadN m attr w s y fun f s => Called f args kw w s y fun v s => y = (.ok v, s)
theorem asyncWrapper_iff {m n a k w s y} : AsyncWrapperAt m n a k w s y ↔ y = asyncWrapper m n a k w s := by
  unfold AsyncWrapperAt asyncWrapper; simp only [bind_run]; exact readP_iff fun _ _ => readN_iff fun _ _ => called_end

/-! ### _set_async_signature (:211-231) -/
def asyncSrc (n : T) : T := cs "async def " ++ (n ++ cs "(*args, **kwargs):\n    _checksig_(*args, **kwargs)\n    return await mock(*args, **kwargs)")
def noPairX : X := typeX (cs "cannot unpack non-iterable NoneType object")
/-- mock, original, instance, is_async_mock; the last one is not looked at. -/
abbrev AsyncSigArgs := V × V × Option V × Option V
/-- As in _set_signature, exec(src, context) stands for context[name] behind it. -/
def setAsyncSig (a : AsyncSigArgs) : M V := do
  let r ← call "_get_signature_object" [a.2.1, dflt a.2.2.1 (.bool false), ← call "isinstance" [a.2.1, cls "type"]]
  if r = .none then raise noPairX else sigPair r fun f g => do
    let _ ← call "_copy_func_details" [f, checkerOf "_set_async_signature" g]
    let n ← text (← readP a.2.1 "__name__")
    let c ← call "exec" [.str (asyncSrc n), dictV [(cs "_checksig_", checkerOf "_set_async_signature" g), (cs "mock", a.1)]]
    let _ ← call "_setup_func" [c, a.1, g]
    let _ ← call "_setup_async_mock" [c]
    return c
def SetAsyncSigAt (a : AsyncSigArgs) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg a.2.2.1 (.bool false) i → On (w.ask "isinstance" [a.2.1, .meth (cs "type")] s) y fun skip s => On (w.ask "_get_signature_object" [a.2.1, i, skip] s) y fun r s =>
  (r = .none → y = (.error (typeX (cs "cannot unpack non-iterable NoneType object")), s)) ∧ (¬r = .none → SigPair r s y fun f g =>
  let ck : V := V.list [.meth (cs "_set_async_signature.<locals>.checksig"), g]
  On (w.ask "_copy_func_details" [f, ck] s) y fun _ s => ReadP a.2.1 "__name__" w s y fun n s => IsText n s y fun n =>
    On (w.ask "exec" [.str (cs "async def " ++ (n ++ cs "(*args, **kwargs):\n    _checksig_(*args, **kwargs)\n    return await mock(*args, **kwargs)")), dictV [(cs "_checksig_", ck), (cs "mock", a.1)]] s) y fun c s =>
    On (w.ask "_setup_func" [c, a.1, g] s) y fun _ s => On (w.ask "_setup_async_mock" [c] s) y fun _ s => y = (.ok c, s))
theorem setAsyncSig_iff {a w s y} : SetAsyncSigAt a w s y ↔ y = setAsyncSig a w s := by
  unfold SetAsyncSigAt setAsyncSig; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run, ask_run]
  refine on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl (sigPair_iff fun f g => ?_)
  simp only [bind_run, ask_run]
  exact on_iff fun _ _ => readP_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### _delegating_property (:355-370) -/
def getOfProp (name the : T) : V := V.list [cls "_delegating_property.<locals>._get", .str name, .str the]
def setOfProp (name the : T) : V := V.list [cls "_delegating_property.<locals>._set", .str name, .str the]
def delegating (name : V) : M V := do
  let _ ← call "_allowed_names.add" [name]
  match name with
  | .str t => call "property" [getOfProp t (cs "_mock_" ++ t), setOfProp t (cs "_mock_" ++ t)]
  | v => if plain v = true then raise (concatX v) else raise badShape
def DelegatingAt (name : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_allowed_names.add" [name] s) y fun _ s =>
  (∀ t, name = .str t → y = w.ask "property" [V.list [.meth (cs "_delegating_property.<locals>._get"), .str t, .str (cs "_mock_" ++ t)], V.list [.meth (cs "_delegating_property.<locals>._set"), .str t, .str (cs "_mock_" ++ t)]] s) ∧
  ((∀ t, name ≠ .str t) → (plain name = true → y = (.error (typeX (cs "can only concatenate str (not \"" ++ (typeName name ++ cs "\") to str"))), s)) ∧ (¬plain name = true → y = (.error badShape, s)))
theorem delegating_iff {n w s y} : DelegatingAt n w s y ↔ y = delegating n w s := by
  unfold DelegatingAt delegating; rw [bind_run]; refine on_iff fun _ s => ?_; split
  · exact ⟨fun l => l.1 _ rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => absurd rfl (q _)⟩⟩
  · next h => rw [ite_run]; exact Iff.trans ⟨fun l => l.2 h, fun l => ⟨fun _ q => absurd q (h _), fun _ => l⟩⟩ (if_iff Iff.rfl Iff.rfl)
/-- `setattr(o, t, v)` for a text t and a plain value o -/
def noSetT (o : V) (t : T) : X := builtinX "AttributeError" [] (cs "'" ++ (typeName o ++ (cs "' object has no attribute '" ++ (t ++ cs "' and no __dict__ for setting new attributes"))))
theorem readN_end {o t w s} {y : R V} : (ReadN o t w s y fun v s => y = (.ok v, s)) ↔ y = readN o t w s := by
  have := readN_iff (o := o) (t := t) (w := w) (s := s) (y := y) (K := fun v s => y = (.ok v, s)) (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl
  rwa [then_pure] at this
/-- _get(self, name=name, _the_name=_the_name): n and t are the two defaults. -/
def propGet (n t : T) (self : V) (name the : Option T) : M V := do
  let g ← readP self "_mock_delegate"
  if g = .none then readN self (dflt the t) else readN g (dflt name n)
def PropGetAt (n t : T) (self : V) (name the : Option T) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg name n m → ∀ u, Arg the t u → ReadP self "_mock_delegate" w s y fun g s =>
  (g = .none → ReadN self u w s y fun v s => y = (.ok v, s)) ∧ (¬g = .none → ReadN g m w s y fun v s => y = (.ok v, s))
theorem propGet_iff {n t o a b w s y} : PropGetAt n t o a b w s y ↔ y = propGet n t o a b w s := by
  unfold PropGetAt propGet; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => if_iff readN_end readN_end
/-- _set(self, value, name=name, _the_name=_the_name) -/
def propSet (n t : T) (self value : V) (name the : Option T) : M V := do
  let g ← readP self "_mock_delegate"
  if g = .none then do let d ← readP self "__dict__"; let _ ← call "[]=" [d, .str (dflt the t), value]; return .none
  else if plain g = true then raise (noSetT g (dflt name n)) else do let _ ← call "setattr" [g, .str (dflt name n), value]; return .none
def PropSetAt (n t : T) (self value : V) (name the : Option T) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg name n m → ∀ u, Arg the t u → ReadP self "_mock_delegate" w s y fun g s =>
  (g = .none → ReadP self "__dict__" w s y fun d s => On (w.ask "[]=" [d, .str u, value] s) y fun _ s => y = (.ok .none, s)) ∧
  (¬g = .none → (plain g = true → y = (.error (noSetT g m), s)) ∧ (¬plain g = true → On (w.ask "setattr" [g, .str m, value] s) y fun _ s => y = (.ok .none, s)))
theorem propSet_iff {n t o v a b w s y} : PropSetAt n t o v a b w s y ↔ y = propSet n t o v a b w s := by
  unfold PropSetAt propSet; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, ite_run, ask_run]
  exact readP_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl))
end PyLean.TextLibs.Pdb.Out.Dt.Ut
