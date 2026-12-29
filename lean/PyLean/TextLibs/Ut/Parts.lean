import PyLean.TextLibs.Ut.Base

/-! Lib/unittest/case.py:46-193: _Outcome, the reports of a skip and of an error, contexts with a cleanup, the cleanups of a module, and the decorators for skips and expected failures, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _Outcome (:45-83). `who` is the name under which its attributes are kept. -/
def outcomeInit (who : String) (result : V) : M V := do
  puts [(cs (who ++ ".expecting_failure"), .bool false), (cs (who ++ ".result"), result)]
  let b ← hasM result "addSubTest"
  puts [(cs (who ++ ".result_supports_subtests"), .bool b), (cs (who ++ ".success"), .bool true), (cs (who ++ ".expectedFailure"), .none)]
  return .none
def outcomeInitA (who : String) (result : Option V) : M V := outcomeInit who (dflt result .none)
def OutcomeMade {β : Type} (who : String) (result : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Has result "addSubTest" w (s.put [(cs (who ++ ".expecting_failure"), .bool false), (cs (who ++ ".result"), result)]) y fun b s =>
  K (s.put [(cs (who ++ ".result_supports_subtests"), .bool b), (cs (who ++ ".success"), .bool true), (cs (who ++ ".expectedFailure"), .none)])
theorem outcomeMade_iff {β : Type} {who r w s} {y : R β} {K} {k : V → S → R β} (h : ∀ s, K s ↔ y = k .none s) : OutcomeMade who r w s y K ↔ y = Then (outcomeInit who r w s) k := by
  unfold outcomeInit OutcomeMade; simp only [bind_run, puts, then_then, then_ok, pure_run]; exact has_iff fun _ _ => h _
def OutcomeInitAt (who : String) (result : V) (w : World) (s : S) (y : R V) : Prop := OutcomeMade who result w s y fun s => y = (.ok .none, s)
theorem outcomeInit_iff {who r w s y} : OutcomeInitAt who r w s y ↔ y = outcomeInit who r w s := by
  have := outcomeMade_iff (who := who) (r := r) (w := w) (s := s) (y := y) (K := fun s => y = (.ok .none, s)) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl
  rwa [then_pure] at this

/-- `sys.exc_info()` in a clause that handles e -/
def excInfo (e : X) : V := V.list [.meth (e.mro.headD []), excObj e, .meth (cs "traceback")]
def oc : T := cs "_Outcome"
/-- The clauses behind `except` (:60-77) -/
def handlePart (who : String) (tc : V) (sub : Bool) (e : X) : M V :=
  if e.is "KeyboardInterrupt" = true then raise e
  else if e.is "SkipTest" = true then do
    set (who ++ ".success") (.bool false)
    let r ← fieldM who oc "result"
    let _ ← call "_addSkip" [r, tc, .str e.text]
    return .none
  else if e.is "_ShouldStop" = true then return .none
  else do
    if (← truthM (← fieldM who oc "expecting_failure")) = true then do set (who ++ ".expectedFailure") (excInfo e); return .none
    else do
      set (who ++ ".success") (.bool false)
      let r ← fieldM who oc "result"
      if sub = true then do
        let f ← readP r "addSubTest"
        let t ← readP tc "test_case"
        let _ ← callV f [t, tc, excInfo e]
        return .none
      else do let _ ← call "_addError" [r, tc, excInfo e]; return .none
/-- `else` (:78-80) -/
def goodPart (who : String) (tc : V) (sub : Bool) : M V :=
  if sub = false then return .none
  else do
    if (← truthM (← fieldM who oc "success")) = false then return .none
    else do
      let f ← readP (← fieldM who oc "result") "addSubTest"
      let t ← readP tc "test_case"
      let _ ← callV f [t, tc, .none]
      return .none
/-- `finally` (:82-83), and what r was then goes on -/
def closePart (who : String) (old : V) (r : Except X V) : M V := do
  let a ← fieldM who oc "success"
  let b ← truthM a
  set (who ++ ".success") (if b = true then old else a)
  fun _ s => (r, s)
/-- The context manager is a generator: a StopIteration cannot leave it. -/
def stopX : X := builtinX "RuntimeError" [] (cs "generator raised StopIteration")
def noStop {α : Type} (r : R α) : R α := match r with | (.error e, s) => (.error (if e.is "StopIteration" = true then stopX else e), s) | r => r
def noStopM {α : Type} (m : M α) : M α := fun w s => noStop (m w s)
def testPart (who : String) (tc : V) (sub : Bool) (body : M V) : M V := do
  let old ← fieldM who oc "success"
  set (who ++ ".success") (.bool true)
  fun w s =>
    let r := match body w s with | (.error e, s) => handlePart who tc sub e w s | (.ok _, s) => goodPart who tc sub w s
    noStop (closePart who old r.1 w r.2)
def testPartA (who : String) (tc : V) (sub : Option Bool) (body : M V) : M V := testPart who tc (dflt sub false) body
def Tells {β : Type} (who : String) (tc info : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Field s who oc "result" y fun r => ReadP r "addSubTest" w s y fun f s => ReadP tc "test_case" w s y fun t s => Called f [t, tc, info] [] w s y fun _ s => K s
def HandleAt (who : String) (tc : V) (sub : Bool) (e : X) (w : World) (s : S) (y : R V) : Prop :=
  (e.is "KeyboardInterrupt" = true → y = (.error e, s)) ∧ (¬e.is "KeyboardInterrupt" = true →
  (e.is "SkipTest" = true → Field (s.put [(cs (who ++ ".success"), .bool false)]) who oc "result" y fun r => On (w.ask "_addSkip" [r, tc, .str e.text] (s.put [(cs (who ++ ".success"), .bool false)])) y fun _ s => y = (.ok .none, s)) ∧ (¬e.is "SkipTest" = true →
  (e.is "_ShouldStop" = true → y = (.ok .none, s)) ∧ (¬e.is "_ShouldStop" = true → Field s who oc "expecting_failure" y fun x => Truth x w s y fun x s =>
    (x = true → y = (.ok .none, s.put [(cs (who ++ ".expectedFailure"), excInfo e)])) ∧
    (¬x = true → (sub = true → Tells who tc (excInfo e) w (s.put [(cs (who ++ ".success"), .bool false)]) y fun s => y = (.ok .none, s)) ∧
      (¬sub = true → Field (s.put [(cs (who ++ ".success"), .bool false)]) who oc "result" y fun r => On (w.ask "_addError" [r, tc, excInfo e] (s.put [(cs (who ++ ".success"), .bool false)])) y fun _ s => y = (.ok .none, s))))))
theorem handle_iff {who tc sub e w s y} : HandleAt who tc sub e w s y ↔ y = handlePart who tc sub e w s := by
  unfold handlePart HandleAt Tells; simp only [ite_run, bind_run, set_run, then_ok, raise_run, pure_run]
  refine if_iff Iff.rfl (if_iff (field_iff fun _ => on_iff fun _ _ => Iff.rfl) (if_iff Iff.rfl (field_iff fun _ => truth_iff fun _ _ => if_iff Iff.rfl ?_)))
  by_cases h : sub = true
  · subst h; exact ⟨fun l => (field_iff fun _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl).1 (l.1 rfl), fun l => ⟨fun _ => (field_iff fun _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl).2 l, fun q => absurd rfl q⟩⟩
  · cases sub with
    | true => exact absurd rfl h
    | false => exact ⟨fun l => (field_iff fun _ => on_iff fun _ _ => Iff.rfl).1 (l.2 h), fun l => ⟨fun q => absurd q h, fun _ => (field_iff fun _ => on_iff fun _ _ => Iff.rfl).2 l⟩⟩
def GoodAt (who : String) (tc : V) (sub : Bool) (w : World) (s : S) (y : R V) : Prop := (sub = false → y = (.ok .none, s)) ∧ (¬sub = false → Field s who oc "success" y fun x => Truth x w s y fun x s =>
  (x = false → y = (.ok .none, s)) ∧ (¬x = false → Tells who tc .none w s y fun s => y = (.ok .none, s)))
theorem good_iff {who tc sub w s y} : GoodAt who tc sub w s y ↔ y = goodPart who tc sub w s := by unfold goodPart GoodAt Tells; ut
/-- success is what it was before if the part left it true, and stays false else; then the part ends as h does. -/
def CloseAt (who : String) (old : V) (h : R V) (w : World) (y : R V) : Prop := Field h.2 who oc "success" y fun a => Truth a w h.2 y fun b s => (b = true → y = (h.1, s.put [(cs (who ++ ".success"), old)])) ∧ (¬b = true → y = (h.1, s.put [(cs (who ++ ".success"), a)]))
theorem close_iff {who old h w y} : CloseAt who old h w y ↔ y = closePart who old h.1 w h.2 := by
  unfold closePart CloseAt; simp only [bind_run, set_run, then_ok]
  refine field_iff fun _ => truth_iff fun b s => ?_
  cases b
  · exact ⟨fun l => l.2 (by decide), fun l => ⟨fun q => (by cases q), fun _ => l⟩⟩
  · exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd rfl q⟩⟩
/-- y is x, but a StopIteration became a RuntimeError. -/
def NoStop {α : Type} (x y : R α) : Prop := (∀ e s, x = (.error e, s) → e.is "StopIteration" = true → y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) ∧ ((¬∃ e s, x = (.error e, s) ∧ e.is "StopIteration" = true) → y = x)
theorem noStop_iff {α : Type} {x y : R α} : NoStop x y ↔ y = noStop x := by
  unfold NoStop noStop stopX
  rcases x with ⟨e | v, s⟩
  · simp only
    by_cases h : e.is "StopIteration" = true
    · rw [if_pos h]; exact ⟨fun l => l.1 _ _ rfl h, fun l => ⟨fun _ _ q _ => (by cases q; exact l), fun q => absurd ⟨_, _, rfl, h⟩ q⟩⟩
    · rw [if_neg h]; exact ⟨fun l => l.2 fun ⟨_, _, q, p⟩ => (by cases q; exact h p), fun l => ⟨fun _ _ q p => (by cases q; exact absurd p h), fun _ => l⟩⟩
  · exact ⟨fun l => l.2 fun ⟨_, _, q, _⟩ => (by cases q), fun l => ⟨fun _ _ q => (by cases q), fun _ => l⟩⟩
def TestPartAt (who : String) (tc : V) (sub : Bool) (body : M V) (w : World) (s : S) (y : R V) : Prop := Field s who oc "success" y fun old =>
  ∀ h, (∀ r s1, body w (s.put [(cs (who ++ ".success"), .bool true)]) = (r, s1) → (∀ e, r = .error e → HandleAt who tc sub e w s1 h) ∧ (∀ v, r = .ok v → GoodAt who tc sub w s1 h)) → ∀ x, CloseAt who old h w x → NoStop x y
theorem testPart_iff {who tc sub body w s y} : TestPartAt who tc sub body w s y ↔ y = testPart who tc sub body w s := by
  unfold testPart TestPartAt; simp only [bind_run, set_run, then_ok]
  refine field_iff fun old => ?_
  refine (one_iff (c := (match body w (s.put [(cs (who ++ ".success"), .bool true)]) with | (.error e, s) => handlePart who tc sub e w s | (.ok _, s) => goodPart who tc sub w s : R V)) fun h => ?_).trans ((one_iff fun x => close_iff).trans noStop_iff)
  rcases body w (s.put [(cs (who ++ ".success"), .bool true)]) with ⟨e | v, s1⟩
  · exact ⟨fun l => handle_iff.1 ((l _ _ rfl).1 e rfl), fun l r s2 q => (by cases q; exact ⟨fun _ q => (by cases q; exact handle_iff.2 l), fun _ q => (by cases q)⟩)⟩
  · exact ⟨fun l => good_iff.1 ((l _ _ rfl).2 v rfl), fun l r s2 q => (by cases q; exact ⟨fun _ q => (by cases q), fun _ q => (by cases q; exact good_iff.2 l)⟩)⟩

/-! ### _addSkip, _addError, _id (:86-103) -/
def addSkipU (result tc reason : V) : M V := do
  let f ← getOr result "addSkip" .none
  if f = .none then do
    let _ ← call "warnings.warn" [st "TestResult has no addSkip method, skips not reported", cls "RuntimeWarning", .int 2]
    let g ← readP result "addSuccess"
    let _ ← callV g [tc]
    return .none
  else do let _ ← callV f [tc, reason]; return .none
def AddSkipUAt (result tc reason : V) (w : World) (s : S) (y : R V) : Prop := GetOr result "addSkip" .none w s y fun f s =>
  (f = .none → On (w.ask "warnings.warn" [.str (cs "TestResult has no addSkip method, skips not reported"), .meth (cs "RuntimeWarning"), .int 2] s) y fun _ s => ReadP result "addSuccess" w s y fun g s => Called g [tc] [] w s y fun _ s => y = (.ok .none, s)) ∧
  (¬f = .none → Called f [tc, reason] [] w s y fun _ s => y = (.ok .none, s))
theorem addSkipU_iff {a b c w s y} : AddSkipUAt a b c w s y ↔ y = addSkipU a b c w s := by unfold addSkipU AddSkipUAt; ut
/-- `v[0]` of a tuple -/
def firstM (v : V) : M V := match v with | .cons a _ => return a | _ => raise badShape
def First {β : Type} (v : V) (s : S) (y : R β) (K : V → Prop) : Prop := (∀ a l, v = .cons a l → K a) ∧ ((¬∃ a l, v = .cons a l) → y = (.error badShape, s))
theorem first_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : First v s y K ↔ y = Then (firstM v w s) k := by
  unfold First
  by_cases q : ∃ a l, v = .cons a l
  · obtain ⟨a, l, rfl⟩ := q; exact ⟨fun l => (h a).1 (l.1 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q; exact (h a).2 l), fun q => absurd ⟨_, _, rfl⟩ q⟩⟩
  · have e : firstM v w s = (.error badShape, s) := by unfold firstM; split
                                                       · exact absurd ⟨_, _, rfl⟩ q
                                                       · rfl
    rw [e]; exact ⟨fun l => l.2 q, fun l => ⟨fun a b p => absurd ⟨a, b, p⟩ q, fun _ => l⟩⟩
def addErrorU (result test info : V) : M V :=
  if result = .none then return .none else if info = .none then return .none else do
    let c ← firstM info
    let f ← readP test "failureException"
    if (← call "issubclass" [c, f]).tru = true then do let _ ← callV (← readP result "addFailure") [test, info]; return .none
    else do let _ ← callV (← readP result "addError") [test, info]; return .none
def AddErrorUAt (result test info : V) (w : World) (s : S) (y : R V) : Prop := (result = .none → y = (.ok .none, s)) ∧ (¬result = .none → (info = .none → y = (.ok .none, s)) ∧ (¬info = .none → First info s y fun c =>
  ReadP test "failureException" w s y fun f s => On (w.ask "issubclass" [c, f] s) y fun b s => (b.tru = true → ReadP result "addFailure" w s y fun g s => Called g [test, info] [] w s y fun _ s => y = (.ok .none, s)) ∧
    (¬b.tru = true → ReadP result "addError" w s y fun g s => Called g [test, info] [] w s y fun _ s => y = (.ok .none, s))))
theorem addErrorU_iff {a b c w s y} : AddErrorUAt a b c w s y ↔ y = addErrorU a b c w s := by
  unfold addErrorU AddErrorUAt; simp only [bind_run, ite_run, ask_run, then_then, then_ite]
  exact if_iff Iff.rfl (if_iff Iff.rfl (first_iff fun _ => readP_iff fun _ _ => on_iff fun _ _ => if_iff (readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl) (readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl)))
def idU (obj : V) : M V := return obj

/-! ### _enter_context (:106-127) -/
def noContext (m q : T) (async : Bool) : T := cs "'" ++ (m ++ (cs "." ++ (q ++ (cs "' object does not support the context manager protocol" ++
  if async = true then cs " but it supports the asynchronous context manager protocol. Did you mean to use enterAsyncContext()?" else []))))
/-- Both attributes are read, the first one first. -/
def readTwo (c : V) (a b : String) : M (V × V) := do let x ← readP c a; let y ← readP c b; return (x, y)
def enterContext (cm addcleanup : V) : M V := do
  let c ← call "type" [cm]
  let (enter, exit) ← tryX (readTwo c "__enter__" "__exit__") ["AttributeError"] fun _ => do
    let m ← shown (← readP c "__module__")
    let q ← shown (← readP c "__qualname__")
    let async ← tryX (do let _ ← readTwo c "__aenter__" "__aexit__"; return true) ["AttributeError"] fun _ => return false
    raise (typeX (noContext m q async))
  let r ← callV enter [cm]
  let _ ← callV addcleanup [exit, cm, .none, .none, .none]
  return r
def TwoAt (c : V) (a b : String) (w : World) (s : S) (y : R (V × V)) : Prop := ReadP c a w s y fun u s => ReadP c b w s y fun v s => y = (.ok (u, v), s)
theorem two_iff {c a b w s y} : TwoAt c a b w s y ↔ y = readTwo c a b w s := by unfold readTwo TwoAt; ut
def EnterContextAt (cm addcleanup : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [cm] s) y fun c s => ∀ x, TwoAt c "__enter__" "__exit__" w s x →
  Or x ["AttributeError"] y (fun _ s => ReadP c "__module__" w s y fun m s => Shown m w s y fun m s => ReadP c "__qualname__" w s y fun q s => Shown q w s y fun q s => ∀ x, TwoAt c "__aenter__" "__aexit__" w s x → Or x ["AttributeError"] y
      (fun _ s => y = (.error (typeX (cs "'" ++ (m ++ (cs "." ++ (q ++ cs "' object does not support the context manager protocol"))))), s))
      (fun _ s => y = (.error (typeX (cs "'" ++ (m ++ (cs "." ++ (q ++ (cs "' object does not support the context manager protocol" ++ cs " but it supports the asynchronous context manager protocol. Did you mean to use enterAsyncContext()?")))))), s)))
    fun f s => Called f.1 [cm] [] w s y fun r s => Called addcleanup [f.2, cm, .none, .none, .none] [] w s y fun _ s => y = (.ok r, s)
theorem or_then {α β : Type} {r : R α} {c} {g : X → S → R β} {k : α → S → R β} {y : R β} {z} (h : z = Else r c g k) : y = z ↔ y = Else r c g k := by rw [h]
theorem enterContext_iff {a b w s y} : EnterContextAt a b w s y ↔ y = enterContext a b w s := by
  unfold enterContext EnterContextAt; simp only [bind_run, ask_run, then_then, try_run, then_else, pure_run, then_ok, raise_run, then_error]
  refine on_iff fun c s => (one_iff fun _ => two_iff).trans (or_iff (fun _ s => readP_iff fun _ _ => shown_iff fun _ _ => readP_iff fun _ _ => shown_iff fun _ s => (one_iff fun _ => two_iff).trans ?_) fun f s => called_iff fun _ _ => called_iff fun _ _ => Iff.rfl)
  rcases readTwo c "__aenter__" "__aexit__" _ s with ⟨e | v, s⟩
  · refine (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans ?_
    unfold Else noContext; simp only [then_error]
    by_cases h : (["AttributeError"].any e.is) = true
    · rw [if_pos h, if_pos h]; simp only [then_ok, Bool.false_eq_true, if_false, List.append_nil]
    · rw [if_neg h, if_neg h]
  · exact (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans Iff.rfl

/-! ### The cleanups of the module (:130-152) -/
def addModuleCleanup (f : V) (args : List V) (kw : Names) : M V := do
  let l ← listU (← heldM "case._module_cleanups" (noName "_module_cleanups"))
  setIn "case._module_cleanups" (V.list (l ++ [triple f args kw]))
  return .none
def IsList {β : Type} (v : V) (s : S) (y : R β) (K : List V → Prop) : Prop := (∀ l, (inner v).members = some l → K l) ∧ ((inner v).members = none → y = (.error badShape, s))
theorem list_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v, K v ↔ y = k v s) : IsList v s y K ↔ y = Then (listU v w s) k := by
  unfold IsList listU; cases (inner v).members with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some m => exact ⟨fun l => (h m).1 (l.1 m rfl), fun l => ⟨fun _ q => (by cases q; exact (h m).2 l), fun q => by cases q⟩⟩
def ModuleCleanups {β : Type} (s : S) (y : R β) (K : List V → Prop) : Prop := Held s "case._module_cleanups" (builtinX "NameError" [] (cs "name '_module_cleanups' is not defined")) y fun v => IsList v s y K
def AddModuleCleanupAt (f : V) (args : List V) (kw : Names) (s : S) (y : R V) : Prop := ModuleCleanups s y fun l => y = (.ok .none, s.putIn (cs "case._module_cleanups") (V.list (l ++ [V.list [f, V.list args, dictV kw]])))
theorem addModuleCleanup_iff {a b c w s y} : AddModuleCleanupAt a b c s y ↔ y = addModuleCleanup a b c w s := by unfold addModuleCleanup AddModuleCleanupAt ModuleCleanups; simp only [bind_run, then_then]; exact held_iff fun _ => list_iff fun _ => Iff.rfl
def enterModuleContext (cm : V) : M V := call "_enter_context" [cm, cls "addModuleCleanup"]
/-- One turn of the loop; exs are the exceptions so far. -/
def moduleStep (exs : List V) : M (List V ⊕ V) := do
  let l ← listU (← heldM "case._module_cleanups" (noName "_module_cleanups"))
  match l.getLast? with
  | none => if exs = [] then return .inr .none else raiseV (← call "ExceptionGroup" [st "module cleanup failed", V.list exs])
  | some c => do
    setIn "case._module_cleanups" (V.list l.dropLast)
    tryX (do let _ ← runTriple c; return .inl exs) ["Exception"] fun e => return .inl (exs ++ [excObj e])
def doModuleCleanups (n : Nat) : World → S → Option (R V) := loopM moduleStep n []
/-- The last cleanup is taken off the list, then called; an Exception is kept and the loop goes on. Without a cleanup the loop is over: the kept ones are raised as one group. -/
def ModuleStepAt (w : World) (exs : List V) (s : S) (y : R (List V ⊕ V)) : Prop := ModuleCleanups s y fun l =>
  (l = [] → (exs = [] → y = (.ok (.inr .none), s)) ∧ (¬exs = [] → On (w.ask "ExceptionGroup" [.str (cs "module cleanup failed"), V.list exs] s) y fun g s => Raised g s y)) ∧
  ∀ i c, l = i ++ [c] → ∀ x, TripleAt c w (s.putIn (cs "case._module_cleanups") (V.list i)) x → Or x ["Exception"] y (fun e s => y = (.ok (.inl (exs ++ [excObj e])), s)) fun _ s => y = (.ok (.inl exs), s)
theorem try_after {α β : Type} {m : M α} {b : β} {c h w s} : tryX (do let _ ← m; return b) c h w s = Else (m w s) c (fun e s => h e w s) fun _ s => (.ok b, s) := by
  rw [try_run, bind_run]; unfold Else; rcases m w s with ⟨_ | _, _⟩ <;> rfl
theorem moduleStep_iff {w exs s y} : ModuleStepAt w exs s y ↔ y = moduleStep exs w s := by
  unfold moduleStep ModuleStepAt ModuleCleanups; simp only [bind_run, then_then]
  refine held_iff fun _ => list_iff fun l => last_cases.trans ?_
  cases l.getLast? with
  | none => simp only [ite_run, bind_run, ask_run]; exact if_iff Iff.rfl (on_iff fun _ _ => raised_iff)
  | some c => simp only [bind_run, setIn_run, then_ok, try_after]; exact (one_iff fun _ => triple_iff).trans (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)

/-! ### skip, skipIf, skipUnless, expectedFailure (:155-193). A closure is written with what it keeps. -/
def decoratorOf (reason : V) : V := V.list [cls "decorator", reason]
def wrapperOf (reason : V) : V := V.list [cls "skip_wrapper", reason]
def marked (item reason : V) : M V := do
  let _ ← setV item "__unittest_skip__" (.bool true)
  let _ ← setV item "__unittest_skip_why__" (reason)
  return item
/-- `decorator(test_item)` -/
def decorate (reason item : V) : M V := do
  if (← call "isinstance" [item, cls "type"]).tru = true then marked item reason
  else do
    let d ← call "functools.wraps" [item]
    marked (← callV d [wrapperOf reason]) reason
/-- `skip_wrapper(*args, **kwargs)` -/
def skipWrapper (reason : V) (_args : List V) (_kw : Names) : M V := do raiseV (← call "SkipTest" [reason])
def skipU (reason : V) : M V := do
  if (← call "isinstance" [reason, cls "function"]).tru = true then decorate (.str []) reason else return decoratorOf reason
def skipIf (condition reason : V) : M V := do if (← truthM condition) = true then call "skip" [reason] else return cls "_id"
def skipUnless (condition reason : V) : M V := do if (← truthM condition) = false then call "skip" [reason] else return cls "_id"
def expectedFailureU (item : V) : M V := do let _ ← setV item "__unittest_expecting_failure__" (.bool true); return item
def MarkedAt (item reason : V) (w : World) (s : S) (y : R V) : Prop := Put item "__unittest_skip__" (.bool true) w s y fun s => Put item "__unittest_skip_why__" (reason) w s y fun s => y = (.ok item, s)
/-- What is no class is put into a wrapper, which knows the reason; then the class or the wrapper gets the two marks, and is the answer. -/
def DecorateAt (reason item : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [item, .meth (cs "type")] s) y fun b s => (b.tru = true → MarkedAt item reason w s y) ∧
  (¬b.tru = true → On (w.ask "functools.wraps" [item] s) y fun d s => Called d [V.list [.meth (cs "skip_wrapper"), reason]] [] w s y fun f s => MarkedAt f reason w s y)
theorem marked_iff {a b w s y} : MarkedAt a b w s y ↔ y = marked a b w s := by unfold marked MarkedAt; ut
theorem decorate_iff {a b w s y} : DecorateAt a b w s y ↔ y = decorate a b w s := by
  unfold decorate DecorateAt; simp only [bind_run, ite_run, ask_run]; exact on_iff fun _ _ => if_iff marked_iff (on_iff fun _ _ => called_iff fun _ _ => marked_iff)
def SkipWrapperAt (reason : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "SkipTest" [reason] s) y fun e s => Raised e s y
def SkipUAt (reason : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [reason, .meth (cs "function")] s) y fun b s => (b.tru = true → DecorateAt (.str []) reason w s y) ∧ (¬b.tru = true → y = (.ok (V.list [.meth (cs "decorator"), reason]), s))
theorem skipU_iff {a w s y} : SkipUAt a w s y ↔ y = skipU a w s := by unfold skipU SkipUAt; simp only [bind_run, ite_run, ask_run]; exact on_iff fun _ _ => if_iff decorate_iff Iff.rfl
theorem skipWrapper_iff {a b c w s y} : SkipWrapperAt a w s y ↔ y = skipWrapper a b c w s := by unfold skipWrapper SkipWrapperAt; ut
def SkipIfAt (condition reason : V) (w : World) (s : S) (y : R V) : Prop := Truth condition w s y fun b s => (b = true → y = w.ask "skip" [reason] s) ∧ (¬b = true → y = (.ok (.meth (cs "_id")), s))
theorem skipIf_iff {a b w s y} : SkipIfAt a b w s y ↔ y = skipIf a b w s := by unfold skipIf SkipIfAt; ut
def SkipUnlessAt (condition reason : V) (w : World) (s : S) (y : R V) : Prop := Truth condition w s y fun b s => (b = false → y = w.ask "skip" [reason] s) ∧ (¬b = false → y = (.ok (.meth (cs "_id")), s))
theorem skipUnless_iff {a b w s y} : SkipUnlessAt a b w s y ↔ y = skipUnless a b w s := by unfold skipUnless SkipUnlessAt; ut
def ExpectedFailureAt (item : V) (w : World) (s : S) (y : R V) : Prop := Put item "__unittest_expecting_failure__" (.bool true) w s y fun s => y = (.ok item, s)
theorem expectedFailureU_iff {a w s y} : ExpectedFailureAt a w s y ↔ y = expectedFailureU a w s := by unfold expectedFailureU ExpectedFailureAt; ut
end PyLean.TextLibs.Pdb.Out.Dt.Ut
