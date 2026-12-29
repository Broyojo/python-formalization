import PyLean.TextLibs.Ut.Checks
import PyLean.TextLibs.Ut.SuiteRun

/-! Lib/unittest/mock.py, CPython 3.15.2: calling a mock (:421-431, 1137-1261), its return_value and side_effect (:578-633), its parents (:394-418, 510-531), and _check_spec_arg_typos (:1326-1332), with their laws. The mock is an object whose attributes and methods are asked. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### What the functions share -/
def defaultV : V := cls "DEFAULT"
/-- `raise v` for a v that _is_exception takes: an exception itself; a class is called without arguments first, and gives an exception. -/
def raiseIt (v : V) : M V := match asX v with | some e => raise e | none => if plain v = true then raise noExcX else do raiseV (← call "()" [v])
def RaisedIt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ e, asX v = some e → y = (.error e, s)) ∧ (asX v = none → (plain v = true → y = (.error (builtinX "TypeError" [] (cs "exceptions must derive from BaseException")), s)) ∧ (¬plain v = true → On (w.ask "()" [v] s) y fun r s => Raised r s y))
theorem raisedIt_iff {v w s y} : RaisedIt v w s y ↔ y = raiseIt v w s := by
  unfold RaisedIt raiseIt; rw [opt_iff]; cases asX v with
  | some e => exact Iff.rfl
  | none => dsimp only; rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => raised_iff)
/-- `a + b`; two values that are no texts are out of scope -/
def plusM (a b : V) : M V := match a with | .str t => concatM t b | a => if plain a = true then (match b with | .str _ => raise (typeX (cs "unsupported operand type(s) for +: '" ++ (typeName a ++ cs "' and 'str'"))) | _ => raise badShape) else call "+" [a, b]
def Plus {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ t, a = .str t → ∀ r, ConcatAt t b w s r → On r y K) ∧ ((∀ t, a ≠ .str t) →
  (plain a = true → ((∃ t, b = .str t) → y = (.error (typeX (cs "unsupported operand type(s) for +: '" ++ (typeName a ++ cs "' and 'str'"))), s)) ∧ ((¬∃ t, b = .str t) → y = (.error badShape, s))) ∧ (¬plain a = true → On (w.ask "+" [a, b] s) y K))
theorem plus_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Plus a b w s y K ↔ y = Then (plusM a b w s) k := by
  by_cases q : ∃ t, a = .str t
  · obtain ⟨t, rfl⟩ := q
    exact Iff.trans ⟨fun l => l.1 t rfl, fun l => ⟨fun _ p => (by cases p; exact l), fun n => absurd rfl (n t)⟩⟩ ((one_iff fun _ => concat_iff).trans (on_iff h))
  · have n : ∀ t, a ≠ .str t := fun t p => q ⟨t, p⟩
    have e : plusM a b = if plain a = true then (match b with | .str _ => raise (typeX (cs "unsupported operand type(s) for +: '" ++ (typeName a ++ cs "' and 'str'"))) | _ => raise badShape) else call "+" [a, b] := by cases a <;> first | exact absurd rfl (n _) | rfl
    refine Iff.trans ⟨fun l => l.2 n, fun l => ⟨fun t p => absurd p (n t), fun _ => l⟩⟩ ?_
    rw [e, ite_run, then_ite]; refine if_iff ?_ (on_iff h)
    by_cases p : ∃ t, b = .str t
    · obtain ⟨t, rfl⟩ := p; exact ⟨fun l => l.1 ⟨t, rfl⟩, fun l => ⟨fun _ => l, fun p => absurd ⟨t, rfl⟩ p⟩⟩
    · have m : ∀ t, b ≠ .str t := fun t q => p ⟨t, q⟩
      refine Iff.trans ⟨fun l => l.2 p, fun l => ⟨fun q => absurd q p, fun _ => l⟩⟩ ?_
      cases b <;> first | exact absurd rfl (m _) | exact Iff.rfl

/-! ### Constant bodies, and those that pass on (:421-431, 1166-1180) -/
/-- Base.__init__(self, /, *args, **kwargs) and CallableMixin._mock_check_sig(self, /, *args, **kwargs): `pass` -/
def passBody (_ : V × List V × Names) : M V := return .none
def miInit (obj : V) : M V := do let i ← call "iter" [obj]; set "self.obj" i; return .none
def MiInitAt (obj : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "iter" [obj] s) y fun i s => y = (.ok .none, s.put [(cs "self.obj", i)])
theorem miInit_iff {o w s y} : MiInitAt o w s y ↔ y = miInit o w s := by unfold MiInitAt miInit; simp only [bind_run, set_run, then_ok, pure_run]; exact on_iff fun _ _ => Iff.rfl
def miNext (c : T) : M V := do call "next" [← sf c "obj"]
def MiNextAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "obj" y fun i => y = w.ask "next" [i] s
theorem miNext_iff {c w s y} : MiNextAt c w s y ↔ y = miNext c w s := by unfold MiNextAt miNext; rw [bind_run]; exact self_iff fun _ => Iff.rfl
def callMock (o : V) (args : List V) (kw : Names) : M V := do let _ ← methK o "_mock_check_sig" args kw; let _ ← methK o "_increment_mock_call" args kw; methK o "_mock_call" args kw
def CallMockAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop :=
  MethK o "_mock_check_sig" args kw w s y fun _ s => MethK o "_increment_mock_call" args kw w s y fun _ s => MethK o "_mock_call" args kw w s y fun v s => y = (.ok v, s)
theorem callMock_iff {o a k w s y} : CallMockAt o a k w s y ↔ y = callMock o a k w s := by unfold CallMockAt callMock; simp only [bind_run]; exact methK_iff fun _ _ => methK_iff fun _ _ => passOn_iff

/-! ### CallableMixin.__init__ (:1154-1163) -/
structure MixArgs where
  spec : Option V := none
  side : Option V := none
  ret : Option V := none
  wraps : Option V := none
  name : Option V := none
  specSet : Option V := none
  parent : Option V := none
  state : Option V := none
  newName : Option V := none
  newParent : Option V := none
  kw : Names := []
def mixInit (o : V) (a : MixArgs) : M V := do
  let d ← readP o "__dict__"
  let _ ← call "[]=" [d, st "_mock_return_value", dflt a.ret defaultV]
  let p ← call "_safe_super" [cls "CallableMixin", o]
  let n := V.none
  let _ ← methK p "__init__" [dflt a.spec n, dflt a.wraps n, dflt a.name n, dflt a.specSet n, dflt a.parent n, dflt a.state n, dflt a.newName (st ""), dflt a.newParent n] a.kw
  let _ ← setV o "side_effect" (dflt a.side n)
  return .none
def MixInitAt (o : V) (a : MixArgs) (w : World) (s : S) (y : R V) : Prop := ∀ v1, Arg a.spec .none v1 → ∀ v2, Arg a.side .none v2 → ∀ v3, Arg a.ret (.meth (cs "DEFAULT")) v3 → ∀ v4, Arg a.wraps .none v4 → ∀ v5, Arg a.name .none v5 → ∀ v6, Arg a.specSet .none v6 →
  ∀ v7, Arg a.parent .none v7 → ∀ v8, Arg a.state .none v8 → ∀ v9, Arg a.newName (.str []) v9 → ∀ v10, Arg a.newParent .none v10 → ReadP o "__dict__" w s y fun d s => On (w.ask "[]=" [d, .str (cs "_mock_return_value"), v3] s) y fun _ s =>
    On (w.ask "_safe_super" [.meth (cs "CallableMixin"), o] s) y fun p s => MethK p "__init__" [v1, v4, v5, v6, v7, v8, v9, v10] a.kw w s y fun _ s => Put o "side_effect" v2 w s y fun s => y = (.ok .none, s)
theorem mixInit_iff {o a w s y} : MixInitAt o a w s y ↔ y = mixInit o a w s := by
  unfold MixInitAt mixInit; repeat rw [one_iff fun _ => arg_iff]
  simp only [bind_run, pure_run]
  refine readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => methK_iff fun _ _ => ?_
  exact put_iff fun _ _ => Iff.rfl

/-! ### _increment_mock_call (:1182-1232) -/
/-- What leaves a with statement, r, behind the __exit__ of the lock -/
def unlock (r : R V) (w : World) : R V := Then (w.ask "NonCallableMock._lock.__exit__" [] r.2) fun _ s => (r.1, s)
def Unlock (r z : R V) (w : World) : Prop := On (w.ask "NonCallableMock._lock.__exit__" [] r.2) z fun _ s => z = (r.1, s)
theorem unlock_iff {r z w} : Unlock r z w ↔ z = unlock r w := on_iff fun _ _ => Iff.rfl
/-- `_Call((name, args, kwargs))` -/
def kallM (name : V) (args : List V) (kw : Names) : M V := call "_Call" [V.list [name, V.list args, dictV kw]]
/-- `o.n.append(_Call((name, args, kwargs)))` -/
def logCall (o : V) (n : String) (name : V) (args : List V) (kw : Names) : M V := do let f ← readP (← readP o n) "append"; let k ← kallM name args kw; callV f [k]
def LogCall {β : Type} (o : V) (n : String) (name : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop :=
  ReadP o n w s y fun l s => ReadP l "append" w s y fun f s => On (w.ask "_Call" [.cons name (.cons (V.list args) (.cons (dictV kw) .nil))] s) y fun k s => Called f [k] [] w s y fun _ s => K s
theorem logCall_iff {β : Type} {o n m a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : LogCall o n m a b w s y K ↔ y = Then (logCall o n m a b w s) k := by
  unfold LogCall logCall; simp only [bind_run, then_then]; exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => called_iff h
def inLock (o : V) (args : List V) (kw : Names) : M V := do
  let k ← call "_Call" [V.list [V.list args, dictV kw]] [(cs "two", .bool true)]
  let _ ← setV o "call_args" k
  let _ ← meth (← readP o "call_args_list") "append" [k]
  let n ← lenM (← readP o "call_args_list")
  let _ ← setV o "call_count" (.int n)
  return .none
def InLock (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_Call" [.cons (V.list args) (.cons (dictV kw) .nil)] s [(cs "two", .bool true)]) y fun k s => Put o "call_args" k w s y fun s =>
  ReadP o "call_args_list" w s y fun l s => Meth l "append" [k] w s y fun _ s => ReadP o "call_args_list" w s y fun l s => Len l w s y fun n s => Put o "call_count" (.int n) w s y fun s => y = (.ok .none, s)
theorem inLock_iff {o a k w s y} : InLock o a k w s y ↔ y = inLock o a k w s := by
  unfold InLock inLock; simp only [bind_run, pure_run]
  refine on_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => readP_iff fun _ _ => len_iff fun _ _ => ?_
  exact put_iff fun _ _ => Iff.rfl
/-- The variables of the loop: _new_parent, do_method_calls, method_call_name, mock_call_name, is_a_call -/
structure Chain where
  up : V
  methods : Bool
  methodName : V
  name : V
  isCall : V
def countUp (o : V) (args : List V) (kw : Names) : M Chain := do
  let _ ← setV o "called" (.bool true)
  let _ ← call "NonCallableMock._lock.__enter__"
  let _ ← (fun w s => unlock (inLock o args kw w s) w : M V)
  let p ← readP o "_mock_parent"; let m ← readP o "_mock_name"; let n ← readP o "_mock_new_name"
  let c ← eqM n (st "()")
  let _ ← logCall o "mock_calls" (st "") args kw
  let u ← readP o "_mock_new_parent"
  return ⟨u, decide (p ≠ .none), m, n, c⟩
def CountUp {β : Type} (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R β) (K : Chain → S → Prop) : Prop := Put o "called" (.bool true) w s y fun s => On (w.ask "NonCallableMock._lock.__enter__" [] s) y fun _ s =>
  ∀ x, InLock o args kw w s x → ∀ z, Unlock x z w → On z y fun _ s => ReadP o "_mock_parent" w s y fun p s => ReadP o "_mock_name" w s y fun m s => ReadP o "_mock_new_name" w s y fun n s => Compared n (.str (cs "()")) w s y fun c s =>
    LogCall o "mock_calls" (.str []) args kw w s y fun s => ReadP o "_mock_new_parent" w s y fun u s => K ⟨u, decide (p ≠ .none), m, n, c⟩ s
theorem countUp_iff {β : Type} {o a b w s} {y : R β} {K} {k : Chain → S → R β} (h : ∀ c s, K c s ↔ y = k c s) : CountUp o a b w s y K ↔ y = Then (countUp o a b w s) k := by
  unfold CountUp countUp; simp only [bind_run, then_then, pure_run, then_ok]
  refine put_iff fun _ _ => on_iff fun _ _ => ?_
  rw [one_iff fun _ => inLock_iff, one_iff fun _ => unlock_iff]
  exact on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => compared_iff fun _ _ => logCall_iff fun _ _ => readP_iff fun _ _ => h _ _
/-- handle method_calls: what do_method_calls and method_call_name are then -/
def methodsUp (args : List V) (kw : Names) (c : Chain) : M (Bool × V) := do
  if c.methods = true then do
    let _ ← logCall c.up "method_calls" c.methodName args kw
    let p ← readP c.up "_mock_parent"
    if p = .none then return (false, c.methodName) else do let n ← readP c.up "_mock_name"; let t ← plusM n (st "."); let m ← plusM t c.methodName; return (true, m)
  else return (false, c.methodName)
def MethodsUp {β : Type} (args : List V) (kw : Names) (c : Chain) (w : World) (s : S) (y : R β) (K : Bool → V → S → Prop) : Prop :=
  (c.methods = true → LogCall c.up "method_calls" c.methodName args kw w s y fun s => ReadP c.up "_mock_parent" w s y fun p s => (p = .none → K false c.methodName s) ∧
    (¬p = .none → ReadP c.up "_mock_name" w s y fun n s => Plus n (.str (cs ".")) w s y fun t s => Plus t c.methodName w s y fun m s => K true m s)) ∧ (¬c.methods = true → K false c.methodName s)
theorem methodsUp_iff {β : Type} {a b c w s} {y : R β} {K} {k : Bool × V → S → R β} (h : ∀ d m s, K d m s ↔ y = k (d, m) s) : MethodsUp a b c w s y K ↔ y = Then (methodsUp a b c w s) k := by
  unfold MethodsUp methodsUp; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (logCall_iff fun _ _ => readP_iff fun _ _ => if_iff (h _ _ _) (readP_iff fun _ _ => plus_iff fun _ _ => plus_iff fun _ _ => h _ _ _)) (h _ _ _)
/-- What mock_call_name and is_a_call are for the next parent -/
def namesUp (c : Chain) : M (V × V) := do
  if (← truthM (← readP c.up "_mock_new_name")) = true then do
    let b ← truthM c.isCall
    let i ← eqM (← readP c.up "_mock_new_name") (st "()")
    let n ← readP c.up "_mock_new_name"; let t ← plusM n (if b = true then st "" else st "."); let n ← plusM t c.name
    return (n, i)
  else return (c.name, c.isCall)
def NamesUp {β : Type} (c : Chain) (w : World) (s : S) (y : R β) (K : V → V → S → Prop) : Prop := ReadP c.up "_mock_new_name" w s y fun n s => Truth n w s y fun b s =>
  (b = true → Truth c.isCall w s y fun b s => ReadP c.up "_mock_new_name" w s y fun n s => Compared n (.str (cs "()")) w s y fun i s => ReadP c.up "_mock_new_name" w s y fun n s =>
    ∀ dot, (b = true → dot = .str []) → (¬b = true → dot = .str (cs ".")) → Plus n dot w s y fun t s => Plus t c.name w s y fun n s => K n i s) ∧ (¬b = true → K c.name c.isCall s)
theorem dot_iff {b : Bool} {P : V → Prop} : (∀ dot, (b = true → dot = .str []) → (¬b = true → dot = .str (cs ".")) → P dot) ↔ P (if b = true then st "" else st ".") := by
  cases b
  · exact ⟨fun l => l _ (fun q => by cases q) fun _ => rfl, fun l d _ q => by rw [q (by decide)]; exact l⟩
  · exact ⟨fun l => l _ (fun _ => rfl) fun q => absurd rfl q, fun l d q _ => by rw [q rfl]; exact l⟩
theorem namesUp_iff {β : Type} {c w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ n i s, K n i s ↔ y = k (n, i) s) : NamesUp c w s y K ↔ y = Then (namesUp c w s) k := by
  unfold NamesUp namesUp; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (truth_iff fun _ _ => readP_iff fun _ _ => compared_iff fun _ _ => readP_iff fun _ _ => dot_iff.trans (plus_iff fun _ _ => plus_iff fun _ _ => h _ _ _)) (h _ _ _)
/-- none: the part before the loop; then one turn for each parent: it is told of the call, and the names grow by its own. -/
def incStep (o : V) (args : List V) (kw : Names) : Option Chain → M (Option Chain ⊕ V)
  | none => do return .inl (some (← countUp o args kw))
  | some c => if c.up = .none then return .inr .none else do
    let (d, m) ← methodsUp args kw c
    let k ← kallM c.name args kw
    let _ ← meth (← readP c.up "mock_calls") "append" [k]
    let (n, i) ← namesUp c
    let u ← readP c.up "_mock_new_parent"
    return .inl (some ⟨u, d, m, n, i⟩)
def IncStepAt (o : V) (args : List V) (kw : Names) (w : World) (a : Option Chain) (s : S) (x : R (Option Chain ⊕ V)) : Prop := match a with
  | none => CountUp o args kw w s x fun c s => x = (.ok (.inl (some c)), s)
  | some c => (c.up = .none → x = (.ok (.inr .none), s)) ∧ (¬c.up = .none → MethodsUp args kw c w s x fun d m s => On (w.ask "_Call" [.cons c.name (.cons (V.list args) (.cons (dictV kw) .nil))] s) x fun k s =>
    ReadP c.up "mock_calls" w s x fun l s => Meth l "append" [k] w s x fun _ s => NamesUp c w s x fun n i s => ReadP c.up "_mock_new_parent" w s x fun u s => x = (.ok (.inl (some ⟨u, d, m, n, i⟩)), s))
theorem incStep_iff {o args kw} (w a s x) : IncStepAt o args kw w a s x ↔ x = incStep o args kw a w s := by
  cases a with
  | none => unfold IncStepAt incStep; dsimp only; rw [bind_run]; exact countUp_iff fun _ _ => Iff.rfl
  | some c =>
    unfold IncStepAt incStep; dsimp only; simp only [ite_run, bind_run]
    exact if_iff Iff.rfl (methodsUp_iff fun _ _ _ => on_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => namesUp_iff fun _ _ _ => readP_iff fun _ _ => Iff.rfl)

/-! ### _mock_call, _execute_mock_call (:1179-1180, 1234-1261) -/
def mockCall (o : V) (args : List V) (kw : Names) : M V := methK o "_execute_mock_call" args kw
/-- What the side effect gives; none without one -/
def effectM (o : V) (args : List V) (kw : Names) : M V := do
  let e ← readP o "side_effect"
  if e = .none then return defaultV
  else if (← isA "_is_exception" [e]) = true then raiseIt e
  else if (← isA "_callable" [e]) = true then callV e args kw
  else do let r ← call "next" [e]; if (← isA "_is_exception" [r]) = true then raiseIt r else return r
def EffectM (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ReadP o "side_effect" w s y fun e s => (e = .none → K (.meth (cs "DEFAULT")) s) ∧ (¬e = .none → IsA "_is_exception" [e] w s y fun b s =>
  (b = true → ∀ x, RaisedIt e w s x → On x y K) ∧ (¬b = true → IsA "_callable" [e] w s y fun b s => (b = true → Called e args kw w s y K) ∧
    (¬b = true → On (w.ask "next" [e] s) y fun r s => IsA "_is_exception" [r] w s y fun b s => (b = true → ∀ x, RaisedIt r w s x → On x y K) ∧ (¬b = true → K r s))))
theorem effectM_iff {o a b w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : EffectM o a b w s y K ↔ y = Then (effectM o a b w s) k := by
  unfold EffectM effectM; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  have r : ∀ e s, (∀ x, RaisedIt e w s x → On x y K) ↔ y = Then (raiseIt e w s) k := fun e s => (one_iff fun _ => raisedIt_iff).trans (on_iff h)
  exact readP_iff fun _ _ => if_iff (h _ _) (isA_iff fun _ _ => if_iff (r _ _) (isA_iff fun _ _ => if_iff (called_iff h) (on_iff fun _ _ => isA_iff fun _ _ => if_iff (r _ _) (h _ _))))
def execCall (o : V) (args : List V) (kw : Names) : M V := do
  let r ← effectM o args kw
  if r ≠ defaultV then return r else do
  let v ← readP o "_mock_return_value"
  if v ≠ defaultV then readP o "return_value" else do
  let d ← truthM (← readP o "_mock_delegate")
  let own ← (do if d = true then return decide ((← readP (← readP o "_mock_delegate") "return_value") ≠ defaultV) else return false : M Bool)
  if own = true then readP o "return_value" else do
  let x ← readP o "_mock_wraps"
  if x ≠ .none then do let f ← readP o "_mock_wraps"; callV f args kw else readP o "return_value"
def ExecCallAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := EffectM o args kw w s y fun r s =>
  let value := fun s => ReadP o "return_value" w s y fun v s => y = (.ok v, s)
  let wrapped := fun s => ReadP o "_mock_wraps" w s y fun x s => (x ≠ .none → ReadP o "_mock_wraps" w s y fun f s => Called f args kw w s y fun v s => y = (.ok v, s)) ∧ (¬x ≠ .none → value s)
  (r ≠ .meth (cs "DEFAULT") → y = (.ok r, s)) ∧ (¬r ≠ .meth (cs "DEFAULT") → ReadP o "_mock_return_value" w s y fun v s => (v ≠ .meth (cs "DEFAULT") → value s) ∧ (¬v ≠ .meth (cs "DEFAULT") →
    ReadP o "_mock_delegate" w s y fun d s => Truth d w s y fun b s => (b = true → ReadP o "_mock_delegate" w s y fun d s => ReadP d "return_value" w s y fun v s => (v ≠ .meth (cs "DEFAULT") → value s) ∧ (¬v ≠ .meth (cs "DEFAULT") → wrapped s)) ∧ (¬b = true → wrapped s)))
theorem execCall_iff {o a k w s y} : ExecCallAt o a k w s y ↔ y = execCall o a k w s := by
  unfold ExecCallAt execCall; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, decide_eq_true_eq, Bool.false_eq_true, if_false]
  have value : ∀ s, (ReadP o "return_value" w s y fun v s => y = (.ok v, s)) ↔ y = readP o "return_value" w s := fun _ => readP_last
  have wrapped : ∀ s, (ReadP o "_mock_wraps" w s y fun x s => (x ≠ .none → ReadP o "_mock_wraps" w s y fun f s => Called f a k w s y fun v s => y = (.ok v, s)) ∧ (¬x ≠ .none → ReadP o "return_value" w s y fun v s => y = (.ok v, s))) ↔
    y = Then (readP o "_mock_wraps" w s) fun x s => if x ≠ .none then Then (readP o "_mock_wraps" w s) fun f s => callV f a k w s else readP o "return_value" w s := fun _ => readP_iff fun _ _ => if_iff (readP_iff fun _ _ => called_end) (value _)
  exact effectM_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => if_iff (value _) (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => if_iff (value _) (wrapped _)) (wrapped _)))

/-! ### _try_iter (:1137-1149), _check_and_set_parent (:394-418) -/
def tryIter (v : V) : M V := do
  if v = .none then return v else if (← isA "_is_exception" [v]) = true then return v else if (← isA "_callable" [v]) = true then return v
  else tryX (call "iter" [v]) ["TypeError"] fun _ => return v
def TryIterAt (v : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → y = (.ok v, s)) ∧ (¬v = .none → IsA "_is_exception" [v] w s y fun b s => (b = true → y = (.ok v, s)) ∧ (¬b = true → IsA "_callable" [v] w s y fun b s => (b = true → y = (.ok v, s)) ∧
  (¬b = true → Or (w.ask "iter" [v] s) ["TypeError"] y (fun _ s => y = (.ok v, s)) fun i s => y = (.ok i, s))))
theorem tryIter_iff {v w s y} : TryIterAt v w s y ↔ y = tryIter v w s := by
  unfold TryIterAt tryIter; simp only [bind_run, ite_run, try_run]; exact if_iff Iff.rfl (isA_iff fun _ _ => if_iff Iff.rfl (isA_iff fun _ _ => if_iff Iff.rfl (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)))
/-- Has value a name or a parent already? -/
def hasPlace (v : V) : M Bool := do
  if (← truthM (← readP v "_mock_name")) = true then return true else if (← truthM (← readP v "_mock_new_name")) = true then return true
  else if (← readP v "_mock_parent") ≠ .none then return true else if (← readP v "_mock_new_parent") ≠ .none then return true else return false
def HasPlace {β : Type} (v : V) (w : World) (s : S) (y : R β) (Yes No : S → Prop) : Prop := ReadP v "_mock_name" w s y fun n s => Truth n w s y fun b s => (b = true → Yes s) ∧ (¬b = true → ReadP v "_mock_new_name" w s y fun n s => Truth n w s y fun b s => (b = true → Yes s) ∧
  (¬b = true → ReadP v "_mock_parent" w s y fun p s => (p ≠ .none → Yes s) ∧ (¬p ≠ .none → ReadP v "_mock_new_parent" w s y fun p s => (p ≠ .none → Yes s) ∧ (¬p ≠ .none → No s))))
theorem hasPlace_iff {β : Type} {v w s} {y : R β} {Yes No} {k : Bool → S → R β} (h1 : ∀ s, Yes s ↔ y = k true s) (h2 : ∀ s, No s ↔ y = k false s) : HasPlace v w s y Yes No ↔ y = Then (hasPlace v w s) k := by
  unfold HasPlace hasPlace; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (h1 _) (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (h1 _) (readP_iff fun _ _ => if_iff (h1 _) (readP_iff fun _ _ => if_iff (h1 _) (h2 _))))
/-- none: before the loop; else the mock itself, and _parent -/
def parentStep (parent value name newName : V) : Option (V × V) → M (Option (V × V) ⊕ V)
  | none => do
    let v ← call "_extract_mock" [value]
    if (← isA "_is_instance_mock" [v]) = true then (do if (← hasPlace v) = true then return .inr (.bool false) else return .inl (some (v, parent))) else return .inr (.bool false)
  | some (v, p) =>
    if p = .none then do
      if (← truthM newName) = true then do let _ ← setV v "_mock_new_parent" parent; let _ ← setV v "_mock_new_name" newName; nameIt v
      else nameIt v
    else if p = v then return .inr (.bool false) else do return .inl (some (v, ← readP p "_mock_new_parent"))
where nameIt (v : V) : M (Option (V × V) ⊕ V) := do
  if (← truthM name) = true then do let _ ← setV v "_mock_parent" parent; let _ ← setV v "_mock_name" name; return .inr (.bool true) else return .inr (.bool true)
def ParentStepAt (parent value name newName : V) (w : World) (a : Option (V × V)) (s : S) (x : R (Option (V × V) ⊕ V)) : Prop := match a with
  | none => On (w.ask "_extract_mock" [value] s) x fun v s => IsA "_is_instance_mock" [v] w s x fun b s => (b = true → HasPlace v w s x (fun s => x = (.ok (.inr (.bool false)), s)) fun s => x = (.ok (.inl (some (v, parent))), s)) ∧ (¬b = true → x = (.ok (.inr (.bool false)), s))
  | some (v, p) =>
    let named := fun s => Truth name w s x fun b s => (b = true → Put v "_mock_parent" parent w s x fun s => Put v "_mock_name" name w s x fun s => x = (.ok (.inr (.bool true)), s)) ∧ (¬b = true → x = (.ok (.inr (.bool true)), s))
    (p = .none → Truth newName w s x fun b s => (b = true → Put v "_mock_new_parent" parent w s x fun s => Put v "_mock_new_name" newName w s x named) ∧ (¬b = true → named s)) ∧
    (¬p = .none → (p = v → x = (.ok (.inr (.bool false)), s)) ∧ (¬p = v → ReadP p "_mock_new_parent" w s x fun q s => x = (.ok (.inl (some (v, q))), s)))
theorem parentStep_iff {parent value name newName} (w a s x) : ParentStepAt parent value name newName w a s x ↔ x = parentStep parent value name newName a w s := by
  cases a with
  | none =>
    unfold ParentStepAt parentStep; dsimp only; simp only [bind_run, ite_run]
    exact on_iff fun _ _ => isA_iff fun _ _ => if_iff (hasPlace_iff (fun _ => by simp only [if_true, pure_run]) fun _ => by simp only [Bool.false_eq_true, if_false, pure_run]) Iff.rfl
  | some a =>
    obtain ⟨v, p⟩ := a
    unfold ParentStepAt parentStep; dsimp only; simp only [bind_run, ite_run]
    have n : ∀ s, (Truth name w s x fun b s => (b = true → Put v "_mock_parent" parent w s x fun s => Put v "_mock_name" name w s x fun s => x = (.ok (.inr (.bool true)), s)) ∧ (¬b = true → x = (.ok (.inr (.bool true)), s))) ↔ x = parentStep.nameIt parent name v w s := fun s => by
      unfold parentStep.nameIt; simp only [bind_run, ite_run, pure_run]
      refine truth_iff fun _ _ => if_iff (put_iff fun _ _ => ?_) Iff.rfl
      exact put_iff fun _ _ => Iff.rfl
    exact if_iff (truth_iff fun _ _ => if_iff (put_iff fun _ _ => put_iff fun _ _ => n _) (n _)) (if_iff Iff.rfl (readP_iff fun _ _ => Iff.rfl))

/-! ### return_value and side_effect (:578-633), __class__ (:604-607) -/
def getReturn (o : V) : M V := do
  let r ← readP o "_mock_return_value"
  let r ← (do if (← readP o "_mock_delegate") ≠ .none then do readP (← readP o "_mock_delegate") "return_value" else return r : M V)
  if r = defaultV then do
    if (← readP o "_mock_wraps") = .none then do
      let c ← methK o "_get_child_mock" [] [(cs "_new_parent", o), (cs "_new_name", st "()")]
      let _ ← setV o "return_value" c
      return c
    else return r
  else return r
def GetReturnAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mock_return_value" w s y fun r s =>
  let rest := fun r s => (r = .meth (cs "DEFAULT") → ReadP o "_mock_wraps" w s y fun x s => (x = .none → MethK o "_get_child_mock" [] [(cs "_new_parent", o), (cs "_new_name", .str (cs "()"))] w s y fun c s => Put o "return_value" c w s y fun s => y = (.ok c, s)) ∧
    (¬x = .none → y = (.ok r, s))) ∧ (¬r = .meth (cs "DEFAULT") → y = (.ok r, s))
  ReadP o "_mock_delegate" w s y fun d s => (d ≠ .none → ReadP o "_mock_delegate" w s y fun d s => ReadP d "return_value" w s y rest) ∧ (¬d ≠ .none → rest r s)
theorem getReturn_iff {o w s y} : GetReturnAt o w s y ↔ y = getReturn o w s := by
  unfold GetReturnAt getReturn; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  have last : ∀ c s, (Put o "return_value" c w s y fun s => y = (.ok c, s)) ↔ y = Then (setV o "return_value" c w s) fun _ s => (.ok c, s) := fun _ _ => put_iff fun _ _ => Iff.rfl
  exact readP_iff fun _ _ => readP_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff (methK_iff fun _ _ => last _ _) Iff.rfl) Iff.rfl)
    (if_iff (readP_iff fun _ _ => if_iff (methK_iff fun _ _ => last _ _) Iff.rfl) Iff.rfl)
def setReturn (o v : V) : M V := do
  if (← readP o "_mock_delegate") ≠ .none then do let _ ← setV (← readP o "_mock_delegate") "return_value" v; return .none
  else do let _ ← setV o "_mock_return_value" v; let _ ← call "_check_and_set_parent" [o, v, .none, st "()"]; return .none
def SetReturnAt (o v : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mock_delegate" w s y fun d s => (d ≠ .none → ReadP o "_mock_delegate" w s y fun d s => Put d "return_value" v w s y fun s => y = (.ok .none, s)) ∧
  (¬d ≠ .none → Put o "_mock_return_value" v w s y fun s => On (w.ask "_check_and_set_parent" [o, v, .none, .str (cs "()")] s) y fun _ s => y = (.ok .none, s))
theorem setReturn_iff {o v w s y} : SetReturnAt o v w s y ↔ y = setReturn o v w s := by
  unfold SetReturnAt setReturn; simp only [bind_run, ite_run, pure_run]
  refine readP_iff fun _ _ => if_iff (readP_iff fun _ _ => ?_) (put_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
  exact put_iff fun _ _ => Iff.rfl
def getEffect (o : V) : M V := do
  let d ← readP o "_mock_delegate"
  if d = .none then readP o "_mock_side_effect" else do
    let f ← readP d "side_effect"
    if f = .none then return f else if (← isA "callable" [f]) = true then return f else if (← isA "isinstance" [f, cls "_MockIter"]) = true then return f else if (← isA "_is_exception" [f]) = true then return f
    else do let i ← call "_MockIter" [f]; let _ ← setV d "side_effect" i; return i
def GetEffectAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mock_delegate" w s y fun d s => (d = .none → ReadP o "_mock_side_effect" w s y fun v s => y = (.ok v, s)) ∧ (¬d = .none → ReadP d "side_effect" w s y fun f s =>
  (f = .none → y = (.ok f, s)) ∧ (¬f = .none → IsA "callable" [f] w s y fun b s => (b = true → y = (.ok f, s)) ∧ (¬b = true → IsA "isinstance" [f, .meth (cs "_MockIter")] w s y fun b s => (b = true → y = (.ok f, s)) ∧ (¬b = true →
    IsA "_is_exception" [f] w s y fun b s => (b = true → y = (.ok f, s)) ∧ (¬b = true → On (w.ask "_MockIter" [f] s) y fun i s => Put d "side_effect" i w s y fun s => y = (.ok i, s))))))
theorem getEffect_iff {o w s y} : GetEffectAt o w s y ↔ y = getEffect o w s := by
  unfold GetEffectAt getEffect; simp only [bind_run, ite_run, pure_run]
  refine readP_iff fun d _ => if_iff readP_last (readP_iff fun _ _ => if_iff Iff.rfl (isA_iff fun _ _ => if_iff Iff.rfl (isA_iff fun _ _ => if_iff Iff.rfl (isA_iff fun _ _ => if_iff Iff.rfl (on_iff fun i s => ?_)))))
  exact put_iff (o := d) (n := "side_effect") (v := i) (w := w) (s := s) (y := y) (K := fun s => y = (.ok i, s)) (k := fun _ s => (.ok i, s)) fun _ _ => Iff.rfl
def setEffect (o v : V) : M V := do
  let v ← call "_try_iter" [v]
  let d ← readP o "_mock_delegate"
  if d = .none then do let _ ← setV o "_mock_side_effect" v; return .none else do let _ ← setV d "side_effect" v; return .none
def SetEffectAt (o v : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_try_iter" [v] s) y fun v s => ReadP o "_mock_delegate" w s y fun d s =>
  (d = .none → Put o "_mock_side_effect" v w s y fun s => y = (.ok .none, s)) ∧ (¬d = .none → Put d "side_effect" v w s y fun s => y = (.ok .none, s))
theorem putNone {o n v w s} {y : R V} : (Put o n v w s y fun s => y = (.ok .none, s)) ↔ y = Then (setV o n v w s) fun _ s => (.ok .none, s) := put_iff fun _ _ => Iff.rfl
theorem setEffect_iff {o v w s y} : SetEffectAt o v w s y ↔ y = setEffect o v w s := by
  unfold SetEffectAt setEffect; simp only [bind_run, ite_run, pure_run]; exact on_iff fun _ _ => readP_iff fun _ _ => if_iff putNone putNone
def mockClass (o : V) : M V := do if (← readP o "_spec_class") = .none then call "type" [o] else readP o "_spec_class"
def MockClassAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_spec_class" w s y fun c s => (c = .none → y = w.ask "type" [o] s) ∧ (¬c = .none → ReadP o "_spec_class" w s y fun v s => y = (.ok v, s))
theorem mockClass_iff {o w s y} : MockClassAt o w s y ↔ y = mockClass o w s := by unfold MockClassAt mockClass; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => if_iff Iff.rfl readP_last

/-! ### attach_mock, mock_add_spec (:510-531), _check_spec_arg_typos (:1326-1332) -/
def attachMock (o m attr : V) : M V := do
  let i ← call "_extract_mock" [m]
  let _ ← setV i "_mock_parent" .none; let _ ← setV i "_mock_new_parent" .none; let _ ← setV i "_mock_name" (st ""); let _ ← setV i "_mock_new_name" .none
  let _ ← call "setattr" [o, attr, m]
  return .none
def AttachMockAt (o m attr : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_extract_mock" [m] s) y fun i s => Put i "_mock_parent" .none w s y fun s => Put i "_mock_new_parent" .none w s y fun s => Put i "_mock_name" (.str []) w s y fun s =>
  Put i "_mock_new_name" .none w s y fun s => On (w.ask "setattr" [o, attr, m] s) y fun _ s => y = (.ok .none, s)
theorem attachMock_iff {o m a w s y} : AttachMockAt o m a w s y ↔ y = attachMock o m a w s := by
  unfold AttachMockAt attachMock; simp only [bind_run]; exact on_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => on_iff fun _ _ => Iff.rfl
def addSpec (o spec : V) (specSet : Option V) : M V := do let _ ← meth o "_mock_add_spec" [spec, dflt specSet (.bool false)]; return .none
def AddSpecAt (o spec : V) (specSet : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg specSet (.bool false) v → Meth o "_mock_add_spec" [spec, v] w s y fun _ s => y = (.ok .none, s)
theorem addSpec_iff {o a b w s y} : AddSpecAt o a b w s y ↔ y = addSpec o a b w s := by unfold AddSpecAt addSpec; rw [one_iff fun _ => arg_iff, bind_run]; exact meth_iff fun _ _ => Iff.rfl
def typoX (t : String) : X := builtinX "RuntimeError" [] (cs "'" ++ (cs t ++ cs "' might be a typo; use unsafe=True if this is intended"))
/-- The first of the three names that is a key -/
def typos (kw : Names) : List String → M V | [] => return .none | t :: l => if cs t ∈ kw.map (·.1) then raise (typoX t) else typos kw l
def TyposAt (kw : Names) (s : S) (y : R V) : Prop :=
  (cs "autospect" ∈ kw.map (·.1) → y = (.error (typoX "autospect"), s)) ∧ (cs "autospect" ∉ kw.map (·.1) → (cs "auto_spec" ∈ kw.map (·.1) → y = (.error (typoX "auto_spec"), s)) ∧ (cs "auto_spec" ∉ kw.map (·.1) →
    (cs "set_spec" ∈ kw.map (·.1) → y = (.error (typoX "set_spec"), s)) ∧ (cs "set_spec" ∉ kw.map (·.1) → y = (.ok .none, s))))
theorem typos_iff {kw w s y} : TyposAt kw s y ↔ y = typos kw ["autospect", "auto_spec", "set_spec"] w s := by unfold TyposAt; simp only [typos, ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl))
end PyLean.TextLibs.Pdb.Out.Dt.Ut
