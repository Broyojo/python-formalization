import PyLean.TextLibs.Ut.Result

/-! Lib/unittest/suite.py, CPython 3.15.2, first part: BaseTestSuite, _ErrorHolder and the functions of the module (:11-89, 340-384), with their laws. `isinstance`, `issubclass`, `callable` and `iter` are calls of the outside. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Small steps -/
/-- `for v in l: f(v)` -/
def eachM (f : V → M Unit) : List V → M Unit | [] => return () | v :: l => do f v; eachM f l
def Each (P : V → S → (S → Prop) → Prop) : List V → S → (S → Prop) → Prop | [], s, K => K s | v :: l, s, K => P v s fun s => Each P l s K
theorem each_iff {β : Type} {f : V → M Unit} {P} {w} {y : R β} (hP : ∀ v s K (k : Unit → S → R β), (∀ s, K s ↔ y = k () s) → (P v s K ↔ y = Then (f v w s) k)) :
    ∀ {l s K} {k : Unit → S → R β}, (∀ s, K s ↔ y = k () s) → (Each P l s K ↔ y = Then (eachM f l w s) k)
  | [], _, _, _, h => h _
  | v :: l, _, _, _, h => by unfold Each eachM; rw [bind_run, then_then]; exact hP v _ _ _ fun _ => each_iff hP h
/-- `a += b` -/
def addX (a b : V) : X := match a with | .str _ => typeX (cs "can only concatenate str (not \"" ++ (typeName b ++ cs "\") to str")) | a => typeX (cs "unsupported operand type(s) for +=: '" ++ (typeName a ++ (cs "' and '" ++ (typeName b ++ cs "'"))))
def bothNum (a b : V) : Option Int := match numOf a, numOf b with | some i, some j => some (i + j) | _, _ => none
def bothText (a b : V) : Option T := match a, b with | .str t, .str u => some (t ++ u) | _, _ => none
def addV (a b : V) : M V := match bothNum a b with
  | some n => return .int n
  | none => match bothText a b with
    | some t => return .str t
    | none => if plain a = true ∧ plain b = true then raise (addX a b) else call "+" [a, b]
def Added {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ i j, numOf a = some i → numOf b = some j → K (.int (i + j)) s) ∧ (∀ t u, a = .str t → b = .str u → K (.str (t ++ u)) s) ∧
  ((¬∃ i j, numOf a = some i ∧ numOf b = some j) → (¬∃ t u, a = .str t ∧ b = .str u) → (plain a = true ∧ plain b = true → y = (.error (addX a b), s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask "+" [a, b] s) y K))
theorem bothNum_some {a b n} : bothNum a b = some n ↔ ∃ i j, numOf a = some i ∧ numOf b = some j ∧ n = i + j := by
  unfold bothNum; cases numOf a <;> cases numOf b <;> simp [eq_comm]
theorem bothText_some {a b t} : bothText a b = some t ↔ ∃ x u, a = .str x ∧ b = .str u ∧ t = x ++ u := by
  unfold bothText; cases a <;> cases b <;> simp [eq_comm]
theorem added_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Added a b w s y K ↔ y = Then (addV a b w s) k := by
  unfold Added addV
  cases hn : bothNum a b with
  | some n =>
    obtain ⟨i, j, hi, hj, e⟩ := bothNum_some.1 hn; subst e
    refine ⟨fun l => (h _ _).1 (l.1 i j hi hj), fun l => ⟨fun i' j' hi' hj' => ?_, fun t u ht _ => ?_, fun q => absurd ⟨i, j, hi, hj⟩ q⟩⟩
    · rw [hi] at hi'; rw [hj] at hj'; cases hi'; cases hj'; exact (h _ _).2 l
    · subst ht; cases hi
  | none =>
    have hn' : ¬∃ i j, numOf a = some i ∧ numOf b = some j := fun ⟨i, j, hi, hj⟩ => by rw [bothNum_some.2 ⟨i, j, hi, hj, rfl⟩] at hn; cases hn
    dsimp only
    cases ht : bothText a b with
    | some t =>
      obtain ⟨x, u, hx, hu, e⟩ := bothText_some.1 ht; subst e
      refine ⟨fun l => (h _ _).1 (l.2.1 x u hx hu), fun l => ⟨fun i j hi hj => absurd ⟨i, j, hi, hj⟩ hn', fun x' u' hx' hu' => ?_, fun _ q => absurd ⟨x, u, hx, hu⟩ q⟩⟩
      rw [hx] at hx'; rw [hu] at hu'; cases hx'; cases hu'; exact (h _ _).2 l
    | none =>
      have ht' : ¬∃ t u, a = .str t ∧ b = .str u := fun ⟨t, u, h1, h2⟩ => by rw [bothText_some.2 ⟨t, u, h1, h2, rfl⟩] at ht; cases ht
      dsimp only; rw [ite_run, then_ite]
      refine Iff.trans ⟨fun l => l.2.2 hn' ht', fun l => ⟨fun i j hi hj => absurd ⟨i, j, hi, hj⟩ hn', fun t u h1 h2 => absurd ⟨t, u, h1, h2⟩ ht', fun _ _ => l⟩⟩ (if_iff Iff.rfl (on_iff h))

/-! ### The functions of the module -/
/-- `getattr(parent, attr, lambda: None)()`: only an AttributeError is an attribute that is not there. -/
def callIfExists (parent : V) (attr : T) : M V :=
  if plain parent = true then return .none else do
    match ← tryE (call "getattr" [parent, .str attr]) ["AttributeError"] with
    | .inl _ => return .none
    | .inr f => do let _ ← callV f; return .none
def CallIfExistsAt (parent : V) (attr : T) (w : World) (s : S) (y : R V) : Prop := (plain parent = true → y = (.ok .none, s)) ∧
  (¬plain parent = true → Or (w.ask "getattr" [parent, .str attr] s) ["AttributeError"] y (fun _ s => y = (.ok .none, s)) fun f s => Called f [] [] w s y fun _ s => y = (.ok .none, s))
theorem callIfExists_iff {p a w s y} : CallIfExistsAt p a w s y ↔ y = callIfExists p a w s := by
  unfold CallIfExistsAt callIfExists; rw [ite_run]; refine if_iff Iff.rfl ?_; rw [bind_run, tryE_run]; dsimp only; simp only [bind_run]
  exact or_iff (fun _ _ => Iff.rfl) fun _ _ => called_iff fun _ _ => Iff.rfl
def isNotSuite (test : V) : M V := do match ← tryE (call "iter" [test]) ["TypeError"] with | .inl _ => return .bool true | .inr _ => return .bool false
def IsNotSuiteAt (test : V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "iter" [test] s) ["TypeError"] y (fun _ s => y = (.ok (.bool true), s)) fun _ s => y = (.ok (.bool false), s)
theorem isNotSuite_iff {t w s y} : IsNotSuiteAt t w s y ↔ y = isNotSuite t w s := by unfold IsNotSuiteAt isNotSuite; rw [bind_run, tryE_run]; exact or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### BaseTestSuite -/
def baseInit (tests : Option V) : M V := do
  set "self._tests" (← newM 0 .nil)
  set "self._removed_tests" (.int 0)
  let _ ← call "self.addTests" [dflt tests .nil]
  return .none
def BaseInitAt (tests : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg tests .nil t → On (w.ask "self.addTests" [t] ((s.put [(cs "self._tests", newV s 0 .nil)]).put [(cs "self._removed_tests", .int 0)])) y fun _ s => y = (.ok .none, s)
theorem baseInit_iff {t w s y} : BaseInitAt t w s y ↔ y = baseInit t w s := by
  unfold BaseInitAt baseInit; simp only [bind_run, newM_run, then_ok, then_set, pure_run]
  exact (one_iff fun _ => arg_iff).trans (on_iff fun _ _ => Iff.rfl)
/-- The texts of the members, one after the other -/
def textsOfM : List V → M (List T) | [] => return [] | v :: l => do let t ← reprM v; return t :: (← textsOfM l)
def TextsOf {β : Type} (w : World) (y : R β) : List V → S → (List T → S → Prop) → Prop | [], s, K => K [] s | v :: l, s, K => Repr v w s y fun t s => TextsOf w y l s fun r s => K (t :: r) s
theorem textsOf_iff {β : Type} {w} {y : R β} : ∀ {l s K} {k : List T → S → R β}, (∀ v s, K v s ↔ y = k v s) → (TextsOf w y l s K ↔ y = Then (textsOfM l w s) k)
  | [], _, _, _, h => h _ _
  | v :: l, _, _, _, h => by unfold TextsOf textsOfM; simp only [bind_run, then_then, pure_run, then_ok]; exact repr_iff fun _ _ => textsOf_iff fun _ _ => h _ _
def baseRepr (c : T) : M V := do
  let n ← strM (← call "util.strclass" [.meth c])
  let l ← textsOfM (← iterM me)
  return .str (cs "<" ++ (n ++ (cs " tests=[" ++ (List.intercalate (cs ", ") l ++ cs "]>"))))
def BaseReprAt (c : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "util.strclass" [.meth c] s) y fun n s => Str n w s y fun n s => Iter me w s y fun l s => TextsOf w y l s fun l s => y = (.ok (.str (cs "<" ++ (n ++ (cs " tests=[" ++ (List.intercalate (cs ", ") l ++ cs "]>"))))), s)
theorem baseRepr_iff {c w s y} : BaseReprAt c w s y ↔ y = baseRepr c w s := by
  unfold BaseReprAt baseRepr; simp only [bind_run, then_then]; exact on_iff fun _ _ => str_iff fun _ _ => iter_iff fun _ _ => textsOf_iff fun _ _ => Iff.rfl
/-- The members of two lists of one length, up to the first two that are neither one object nor equal -/
def eqAll : List V → List V → M Bool
  | a :: l, b :: r => if a = b then eqAll l r else do if (← truthM (← eqM a b)) = true then eqAll l r else return false
  | _, _ => return true
def EqAll {β : Type} (w : World) (y : R β) : List V → List V → S → (Bool → S → Prop) → Prop
  | a :: l, b :: r, s, K => (a = b → EqAll w y l r s K) ∧ (¬a = b → Compared a b w s y fun v s => Truth v w s y fun t s => (t = true → EqAll w y l r s K) ∧ (¬t = true → K false s))
  | [], _, s, K => K true s
  | _, [], s, K => K true s
theorem eqAll_iff {β : Type} {w} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l r s}, EqAll w y l r s K ↔ y = Then (eqAll l r w s) k
  | [], [], _ => h _ _
  | [], _ :: _, _ => h _ _
  | _ :: _, [], _ => h _ _
  | a :: l, b :: r, s => by
    unfold EqAll eqAll; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]
    exact if_iff (eqAll_iff h) (compared_iff fun _ _ => truth_iff fun _ _ => if_iff (eqAll_iff h) (h _ _))
def notImplemented : V := cls "NotImplemented"
def baseEq (c : T) (other : V) : M V := do
  if (← truthM (← call "isinstance" [other, .meth c])) = true then do
    let l ← iterM me
    let r ← iterM other
    if l.length = r.length then return .bool (← eqAll l r) else return .bool false
  else return notImplemented
def BaseEqAt (c : T) (other : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [other, .meth c] s) y fun i s => Truth i w s y fun i s => (i = true → Iter me w s y fun l s => Iter other w s y fun r s =>
  (l.length = r.length → EqAll w y l r s fun b s => y = (.ok (.bool b), s)) ∧ (¬l.length = r.length → y = (.ok (.bool false), s))) ∧ (¬i = true → y = (.ok notImplemented, s))
theorem baseEq_iff {c o w s y} : BaseEqAt c o w s y ↔ y = baseEq c o w s := by
  unfold BaseEqAt baseEq; simp only [bind_run, ite_run, pure_run]
  exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (iter_iff fun _ _ => iter_iff fun _ _ => if_iff (eqAll_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl
def baseIter (c : T) : M V := do call "iter" [← sf c "_tests"]
def BaseIterAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_tests" y fun l => y = w.ask "iter" [l] s
theorem baseIter_iff {c w s y} : BaseIterAt c w s y ↔ y = baseIter c w s := by unfold BaseIterAt baseIter; rw [bind_run]; exact self_iff fun _ => Iff.rfl
/-- The tests that are true are asked for their number. -/
def countAll' : List V → V → M V
  | [], n => return n
  | t :: l, n => do if (← truthM t) = true then do countAll' l (← addV n (← meth t "countTestCases")) else countAll' l n
def CountAll' (w : World) (y : R V) : List V → V → S → Prop
  | [], n, s => y = (.ok n, s)
  | t :: l, n, s => Truth t w s y fun b s => (b = true → Meth t "countTestCases" [] w s y fun m s => Added n m w s y fun n s => CountAll' w y l n s) ∧ (¬b = true → CountAll' w y l n s)
theorem countAll'_iff {w y} : ∀ {l n s}, CountAll' w y l n s ↔ y = countAll' l n w s
  | [], _, _ => Iff.rfl
  | t :: l, _, _ => by
    unfold CountAll' countAll'; simp only [bind_run, ite_run]
    exact truth_iff fun _ _ => if_iff (meth_iff fun _ _ => added_iff fun _ _ => countAll'_iff) countAll'_iff
def countTests (c : T) : M V := do let n ← sf c "_removed_tests"; countAll' (← iterM me) n
def CountTestsAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_removed_tests" y fun n => Iter me w s y fun l s => CountAll' w y l n s
theorem countTests_iff {c w s y} : CountTestsAt c w s y ↔ y = countTests c w s := by unfold CountTestsAt countTests; simp only [bind_run]; exact self_iff fun _ => iter_iff fun _ _ => countAll'_iff
def notInstanceX : X := typeX (cs "TestCases and TestSuites must be instantiated before passing them to addTest()")
def noCallX (t : T) : X := typeX (t ++ cs " is not callable")
def twoKinds : V := V.list [cls "TestCase", cls "TestSuite"]
def addTestS (c : T) (test : V) : M V := do
  if (← truthM (← call "callable" [test])) = true then do
    if (← (do if (← truthM (← call "isinstance" [test, cls "type"])) = true then truthM (← call "issubclass" [test, twoKinds]) else return false : M Bool)) = true then raise notInstanceX
    else do appendTo "self._tests" (noField c "_tests") test; return .none
  else do raise (noCallX (← reprM test))
def AddTestAt (c : T) (test : V) (w : World) (s : S) (y : R V) : Prop :=
  let Add (s : S) : Prop := AppendTo "self._tests" (noField c "_tests") test w s y fun s => y = (.ok .none, s)
  On (w.ask "callable" [test] s) y fun b s => Truth b w s y fun b s => (b = true → On (w.ask "isinstance" [test, cls "type"] s) y fun b s => Truth b w s y fun b s =>
    (b = true → On (w.ask "issubclass" [test, twoKinds] s) y fun b s => Truth b w s y fun b s => (b = true → y = (.error notInstanceX, s)) ∧ (¬b = true → Add s)) ∧ (¬b = true → Add s)) ∧
  (¬b = true → Repr test w s y fun t s => y = (.error (noCallX t), s))
theorem addTestS_iff {c t w s y} : AddTestAt c t w s y ↔ y = addTestS c t w s := by
  unfold AddTestAt addTestS; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, raise_run, Bool.false_eq_true, if_false]
  exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (appendTo_iff fun _ => Iff.rfl)) (appendTo_iff fun _ => Iff.rfl)) (repr_iff fun _ _ => Iff.rfl)
def noTextX : X := typeX (cs "tests must be an iterable of tests, not a string")
/-- Where addTests is: before the loop, at the members that are left, or at an iterator that is asked for the next one -/
inductive Ats | start | items (l : List V) | iter (it : V)
  deriving DecidableEq
/-- One step: the check and the iterator, or one turn of `for test in tests: self.addTest(test)`. -/
def addTestsStep (tests : V) : Ats → M (Ats ⊕ V)
  | .start => do
    if (← truthM (← call "isinstance" [tests, cls "str"])) = true then raise noTextX
    else match itemsU tests with
      | some l => return .inl (.items l)
      | none => if plain tests = true then raise (iterX tests) else do return .inl (.iter (← call "iter" [tests]))
  | .items [] => return .inr .none
  | .items (t :: l) => do let _ ← call "self.addTest" [t]; return .inl (.items l)
  | .iter it => do match ← tryE (call "next" [it]) ["StopIteration"] with | .inl _ => return .inr .none | .inr t => do let _ ← call "self.addTest" [t]; return .inl (.iter it)
def AddTestsAt (tests : V) (w : World) (c : Ats) (s : S) (y : R (Ats ⊕ V)) : Prop :=
  (c = .start → On (w.ask "isinstance" [tests, cls "str"] s) y fun b s => Truth b w s y fun b s => (b = true → y = (.error noTextX, s)) ∧
    (¬b = true → (∀ l, itemsU tests = some l → y = (.ok (.inl (.items l)), s)) ∧ (itemsU tests = none → (plain tests = true → y = (.error (iterX tests), s)) ∧ (¬plain tests = true → On (w.ask "iter" [tests] s) y fun it s => y = (.ok (.inl (.iter it)), s))))) ∧
  (c = .items [] → y = (.ok (.inr .none), s)) ∧
  (∀ t l, c = .items (t :: l) → On (w.ask "self.addTest" [t] s) y fun _ s => y = (.ok (.inl (.items l)), s)) ∧
  ∀ it, c = .iter it → Or (w.ask "next" [it] s) ["StopIteration"] y (fun _ s => y = (.ok (.inr .none), s)) fun t s => On (w.ask "self.addTest" [t] s) y fun _ s => y = (.ok (.inl (.iter it)), s)
theorem addTests_iff {tests} : ∀ w c s y, AddTestsAt tests w c s y ↔ y = addTestsStep tests c w s := by
  intro w c s y; unfold AddTestsAt
  rcases c with _ | (_ | ⟨t, l⟩) | it
  · refine Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => (by cases q), fun _ _ q => (by cases q), fun _ q => by cases q⟩⟩ ?_
    unfold addTestsStep; simp only [bind_run, ite_run, raise_run]
    refine on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl ?_
    rw [opt_iff]; cases itemsU tests with
    | some l => exact Iff.rfl
    | none => dsimp only; rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl)
  · exact ⟨fun l => l.2.1 rfl, fun l => ⟨fun q => (by cases q), fun _ => l, fun _ _ q => (by cases q), fun _ q => by cases q⟩⟩
  · refine Iff.trans ⟨fun k => k.2.2.1 t l rfl, fun k => ⟨fun q => (by cases q), fun q => (by cases q), fun _ _ q => (by cases q; exact k), fun _ q => by cases q⟩⟩ ?_
    unfold addTestsStep; simp only [bind_run, pure_run]; exact on_iff fun _ _ => Iff.rfl
  · refine Iff.trans ⟨fun k => k.2.2.2 it rfl, fun k => ⟨fun q => (by cases q), fun q => (by cases q), fun _ _ q => (by cases q), fun _ q => by cases q; exact k⟩⟩ ?_
    unfold addTestsStep; dsimp only; rw [bind_run, tryE_run]; refine or_iff (fun _ _ => Iff.rfl) fun _ _ => ?_; dsimp only; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- `if self._cleanup: self._removeTestAtIndex(index)` -/
def cleanUp (i : Nat) : M Unit := do if (← truthM (← orClass "self._cleanup" (.bool true))) = true then do let _ ← call "self._removeTestAtIndex" [.int i]; return () else return ()
def CleanUp {β : Type} (i : Nat) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := OrClass s "self._cleanup" (.bool true) fun c => Truth c w s y fun b s => (b = true → On (w.ask "self._removeTestAtIndex" [.int i] s) y fun _ s => K s) ∧ (¬b = true → K s)
theorem cleanUp_iff {β : Type} {i w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : CleanUp i w s y K ↔ y = Then (cleanUp i w s) k := by
  unfold CleanUp cleanUp; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]; exact orClass_iff fun _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => h _) (h _)
def baseTurns (result : V) : List V → Nat → M V
  | [], _ => return result
  | t :: l, i => do
    if (← truthM (← readP result "shouldStop")) = true then return result
    else do let _ ← callV t [result]; cleanUp i; baseTurns result l (i + 1)
def BaseTurns (result : V) (w : World) (y : R V) : List V → Nat → S → Prop
  | [], _, s => y = (.ok result, s)
  | t :: l, i, s => ReadP result "shouldStop" w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok result, s)) ∧ (¬b = true → Called t [result] [] w s y fun _ s => CleanUp i w s y fun s => BaseTurns result w y l (i + 1) s)
theorem baseTurns_iff {r w y} : ∀ {l i s}, BaseTurns r w y l i s ↔ y = baseTurns r l i w s
  | [], _, _ => Iff.rfl
  | t :: l, _, _ => by
    unfold BaseTurns baseTurns; simp only [bind_run, ite_run, pure_run]
    exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (called_iff fun _ _ => cleanUp_iff fun _ => baseTurns_iff)
def baseRun (result : V) : M V := do baseTurns result (← iterM me) 0
def BaseRunAt (result : V) (w : World) (s : S) (y : R V) : Prop := Iter me w s y fun l s => BaseTurns result w y l 0 s
theorem baseRun_iff {r w s y} : BaseRunAt r w s y ↔ y = baseRun r w s := by unfold BaseRunAt baseRun; rw [bind_run]; exact iter_iff fun _ _ => baseTurns_iff
/-- The place i of a list of n members, counted from the end when it is negative -/
def placeOf (i : Int) (n : Nat) : Option Nat := if 0 ≤ i ∧ i < n then some i.toNat else if i < 0 ∧ 0 ≤ i + n then some (i + n).toNat else none
def PlaceOf (i : Int) (n k : Nat) : Prop := k < n ∧ (i = k ∨ i = (k : Int) - n)
theorem placeOf_some {i n k} : PlaceOf i n k ↔ placeOf i n = some k := by
  unfold PlaceOf placeOf; split
  · rw [Option.some.injEq]; omega
  · split
    · rw [Option.some.injEq]; omega
    · simp only [reduceCtorEq, iff_false]; omega
def outOf (kind : String) : X := builtinX "IndexError" ["LookupError"] (cs kind ++ cs " index out of range")
def noAssignX : X := builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")
def noPutX (v : V) : X := typeX (cs "'" ++ ((if v.members.isSome = true then cs "tuple" else typeName v) ++ cs "' object does not support item assignment"))
/-- `l[i]`; none is what a TypeError becomes here: that of a value without members, or of an object that is asked -/
def testAt (l : V) (i : Int) : M (Option V) := match zeroOf l with
  | .seq kind m => match placeOf i m.length with | some k => return m[k]? | none => raise (outOf kind)
  | .pairs _ => raise badShape
  | .other => if plain l = true then return none else do match ← tryE (call "[]" [l, .int i]) ["TypeError"] with | .inl _ => return none | .inr t => return some t
def TestFrom {β : Type} (l : V) (i : Int) (w : World) (s : S) (y : R β) (H : S → Prop) (K : V → S → Prop) : Prop := match zeroOf l with
  | .seq kind m => (∀ k t, PlaceOf i m.length k → m[k]? = some t → K t s) ∧ ((¬∃ k, PlaceOf i m.length k) → y = (.error (outOf kind), s))
  | .pairs _ => y = (.error badShape, s)
  | .other => (plain l = true → H s) ∧ (¬plain l = true → Or (w.ask "[]" [l, .int i] s) ["TypeError"] y (fun _ s => H s) K)
theorem testFrom_iff {β : Type} {l i w s} {y : R β} {H K} {k : Option V → S → R β} (h1 : ∀ s, H s ↔ y = k none s) (h : ∀ v s, K v s ↔ y = k (some v) s) : TestFrom l i w s y H K ↔ y = Then (testAt l i w s) k := by
  unfold TestFrom testAt
  cases zeroOf l with
  | pairs _ => exact Iff.rfl
  | other =>
    dsimp only; rw [ite_run, then_ite]; refine if_iff (h1 _) ?_
    rw [bind_run, then_then, tryE_run]; exact or_iff (fun _ _ => h1 _) fun _ _ => h _ _
  | seq kind m =>
    dsimp only; simp only [placeOf_some]
    cases hp : placeOf i m.length with
    | none => exact ⟨fun l => l.2 fun ⟨_, q⟩ => (by cases q), fun l => ⟨fun _ _ q => (by cases q), fun _ => l⟩⟩
    | some n =>
      have hn : n < m.length := (placeOf_some.2 hp).1
      dsimp only; rw [List.getElem?_eq_getElem hn]
      refine ⟨fun l => (h _ _).1 (l.1 n _ rfl (List.getElem?_eq_getElem hn)), fun l => ⟨fun k t q z => ?_, fun q => absurd ⟨n, rfl⟩ q⟩⟩
      cases q; rw [List.getElem?_eq_getElem hn] at z; cases z; exact (h _ _).2 l
/-- `self._tests[i] = None` -/
def fixedKind (l : V) : Bool := plain l || l.members.isSome
def clearAt (c : T) (i : Int) : M Unit := do
  let l ← sf c "_tests"
  match listOf l with
  | some m => match placeOf i m.length with | some k => setIn "self._tests" (V.list (m.set k .none)) | none => raise noAssignX
  | none => if fixedKind l = true then raise (noPutX l) else do let _ ← call "[]=" [l, .int i, .none]; return ()
def ClearAt {β : Type} (c : T) (i : Int) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Self s c "_tests" y fun l =>
  (∀ m, listOf l = some m → (∀ k, PlaceOf i m.length k → K (s.putIn (cs "self._tests") (V.list (m.take k ++ .none :: m.drop (k + 1))))) ∧ ((¬∃ k, PlaceOf i m.length k) → y = (.error noAssignX, s))) ∧
  (listOf l = none → (fixedKind l = true → y = (.error (noPutX l), s)) ∧ (¬fixedKind l = true → On (w.ask "[]=" [l, .int i, .none] s) y fun _ s => K s))
theorem clearAt_iff {β : Type} {c i w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ClearAt c i w s y K ↔ y = Then (clearAt c i w s) k := by
  unfold ClearAt clearAt; rw [bind_run, then_then]; refine self_iff fun l => ?_
  rw [opt_iff]; cases listOf l with
  | none => dsimp only; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_; rw [bind_run, then_then]; exact on_iff fun _ _ => h _
  | some m =>
    dsimp only; simp only [placeOf_some]
    cases hp : placeOf i m.length with
    | none => exact ⟨fun l => l.2 fun ⟨_, q⟩ => (by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
    | some n =>
      have hn : n < m.length := (placeOf_some.2 hp).1
      dsimp only; rw [List.set_eq_take_append_cons_drop, if_pos hn]
      exact ⟨fun l => (h _).1 (l.1 n rfl), fun l => ⟨fun _ q => (by cases q; exact (h _).2 l), fun q => absurd ⟨n, rfl⟩ q⟩⟩
def countRemoved (c : T) (test : V) : M Unit := do
  if (← hasM test "countTestCases") = true then do let n ← sf c "_removed_tests"; set "self._removed_tests" (← addV n (← meth test "countTestCases")) else return ()
def removeTest (c : T) (i : Int) : M V := do
  match ← testAt (← sf c "_tests") i with
  | none => return .none
  | some t => do countRemoved c t; clearAt c i; return .none
/-- A TypeError of the reading ends it; one of the count or of the change goes on. -/
def RemoveTestAt (c : T) (i : Int) (w : World) (s : S) (y : R V) : Prop := Self s c "_tests" y fun l => TestFrom l i w s y (fun s => y = (.ok .none, s)) fun t s =>
  Has t "countTestCases" w s y fun b s => (b = true → Self s c "_removed_tests" y fun n => Meth t "countTestCases" [] w s y fun m s => Added n m w s y fun n s => ClearAt c i w (s.put [(cs "self._removed_tests", n)]) y fun s => y = (.ok .none, s)) ∧
    (¬b = true → ClearAt c i w s y fun s => y = (.ok .none, s))
theorem removeTest_iff {c i w s y} : RemoveTestAt c i w s y ↔ y = removeTest c i w s := by
  unfold RemoveTestAt removeTest countRemoved; rw [bind_run]; refine self_iff fun _ => ?_
  rw [bind_run]; refine testFrom_iff (fun _ => Iff.rfl) fun _ _ => ?_
  dsimp only; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, then_set]
  exact has_iff fun _ _ => if_iff (self_iff fun _ => meth_iff fun _ _ => added_iff fun _ _ => clearAt_iff fun _ => Iff.rfl) (clearAt_iff fun _ => Iff.rfl)
def baseCall (args : List V) (kw : Names) : M V := call "self.run" args kw
def BaseCallAt (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := y = w.ask "self.run" args s kw
theorem baseCall_iff {a k w s y} : BaseCallAt a k w s y ↔ y = baseCall a k w s := Iff.rfl
def baseDebug : M V := do eachM (fun t => do let _ ← meth t "debug"; return ()) (← iterM me); return .none
def BaseDebugAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := Iter me w s y fun l s => Each (fun t s K => Meth t "debug" [] w s y fun _ s => K s) l s fun s => y = (.ok .none, s)
theorem baseDebug_iff {u w s y} : BaseDebugAt u w s y ↔ y = baseDebug w s := by
  unfold BaseDebugAt baseDebug; simp only [bind_run]
  exact iter_iff fun _ _ => each_iff (fun _ _ _ _ h => by simp only [bind_run, then_then, pure_run, then_ok]; exact meth_iff fun _ _ => h _) fun _ => Iff.rfl

/-! ### _ErrorHolder -/
def holderInit (d : V) : M V := do set "self.description" d; return .none
def HolderInitAt (d : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self.description", d)])
theorem holderInit_iff {d w s y} : HolderInitAt d w s y ↔ y = holderInit d w s := Iff.rfl
def holderId (c : T) : M V := sf c "description"
def HolderIdAt (c : T) (_ : World) (s : S) (y : R V) : Prop := Self s c "description" y fun d => y = (.ok d, s)
theorem holderId_iff {c w s y} : HolderIdAt c w s y ↔ y = holderId c w s := by
  have e : holderId c w s = Then (sf c "description" w s) fun v s => ((.ok v, s) : R V) := by unfold holderId; rcases sf c "description" w s with ⟨_ | _, _⟩ <;> rfl
  rw [e]; exact self_iff fun _ => Iff.rfl
def holderRepr (c : T) : M V := do return .str (cs "<ErrorHolder description=" ++ ((← reprM (← sf c "description")) ++ cs ">"))
def HolderReprAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "description" y fun d => Repr d w s y fun t s => y = (.ok (.str (cs "<ErrorHolder description=" ++ (t ++ cs ">"))), s)
theorem holderRepr_iff {c w s y} : HolderReprAt c w s y ↔ y = holderRepr c w s := by unfold HolderReprAt holderRepr; simp only [bind_run]; exact self_iff fun _ => repr_iff fun _ _ => Iff.rfl
def holderStr : M V := call "self.id"
def HolderStrAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := y = w.ask "self.id" [] s
theorem holderStr_iff {u w s y} : HolderStrAt u w s y ↔ y = holderStr w s := Iff.rfl
def holderCall (result : V) : M V := call "self.run" [result]
def HolderCallAt (result : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "self.run" [result] s
theorem holderCall_iff {r w s y} : HolderCallAt r w s y ↔ y = holderCall r w s := Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut
