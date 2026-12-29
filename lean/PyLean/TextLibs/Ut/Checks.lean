import PyLean.TextLibs.Ut.Setup
import PyLean.TextLibs.Ut.Kall

/-! Lib/unittest/mock.py, CPython 3.15.2: the asserts of NonCallableMock on calls, how they compare calls, and their texts (:866-1059), and _AnyComparer (:1121-1135), with their laws. The mock is an object whose attributes and methods are asked. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### What the functions share -/
/-- `self._mock_name or 'mock'` -/
def mockName (o : V) : M V := do let n ← readP o "_mock_name"; if (← truthM n) = true then return n else return st "mock"
def MockName (o : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ReadP o "_mock_name" w s y fun n s => Truth n w s y fun b s => (b = true → K n s) ∧ (¬b = true → K (.str (cs "mock")) s)
theorem mockName_iff {o w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : MockName o w s y K ↔ y = Then (mockName o w s) k := by
  unfold MockName mockName; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (h _ _)
def failT (t : T) : X := builtinX "AssertionError" [] t
/-- `raise AssertionError(t) from c`: what __cause__ of the exception is stands in the state. -/
def raiseFrom (t : T) (c : V) : M V := if c = .none ∨ (asX c).isSome = true then do set "error.__cause__" c; raise (failT t) else raise (typeX (cs "exception causes must derive from BaseException"))
def RaisedFrom (t : T) (c : V) (s : S) (y : R V) : Prop :=
  (c = .none ∨ (asX c).isSome = true → y = (.error (builtinX "AssertionError" [] t), s.put [(cs "error.__cause__", c)])) ∧ (¬(c = .none ∨ (asX c).isSome = true) → y = (.error (builtinX "TypeError" [] (cs "exception causes must derive from BaseException")), s))
theorem raisedFrom_iff {t c w s y} : RaisedFrom t c s y ↔ y = raiseFrom t c w s := by unfold RaisedFrom raiseFrom; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `isinstance(e, Exception)` -/
def isExcept (e : V) : M Bool := isA "isinstance" [e, cls "Exception"]
def IsExcept {β : Type} (e : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := IsA "isinstance" [e, .meth (cs "Exception")] w s y K
theorem isExcept_iff {β : Type} {e w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : IsExcept e w s y K ↔ y = Then (isExcept e w s) k := isA_iff h

/-! ### The two texts (:866-876) -/
def mockSig (o args kwargs : V) : M V := do call "_format_call_signature" [← mockName o, args, kwargs]
def MockSigAt (o args kwargs : V) (w : World) (s : S) (y : R V) : Prop := MockName o w s y fun n s => y = w.ask "_format_call_signature" [n, args, kwargs] s
theorem mockSig_iff {o a k w s y} : MockSigAt o a k w s y ↔ y = mockSig o a k w s := by unfold MockSigAt mockSig; rw [bind_run]; exact mockName_iff fun _ _ => Iff.rfl
/-- `f(*v)`: what is in v; for None, a bool or an int the text of the TypeError names f and is outside. -/
def splat (v : V) : M (List V) := if plain v = true ∧ itemsU v = none then raise badShape else iterM v
def Splat {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (plain v = true ∧ itemsU v = none → y = (.error badShape, s)) ∧ (¬(plain v = true ∧ itemsU v = none) → Iter v w s y K)
theorem splat_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ l s, K l s ↔ y = k l s) : Splat v w s y K ↔ y = Then (splat v w s) k := by unfold Splat splat; rw [ite_run, then_ite]; exact if_iff Iff.rfl (iter_iff h)
def failText (o args kwargs : V) (action : Option V) : M V := do
  let e ← meth o "_format_mock_call_signature" [args, kwargs]
  let c ← readP o "call_args"
  let f ← readP o "_format_mock_call_signature"
  let l ← splat c
  let a ← callV f l
  let t ← strM (dflt action (st "call")); let e ← strM e; let a ← strM a
  return .str (cs "expected " ++ (t ++ (cs " not found.\nExpected: " ++ (e ++ (cs "\n  Actual: " ++ a)))))
def FailTextAt (o args kwargs : V) (action : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg action (.str (cs "call")) n → Meth o "_format_mock_call_signature" [args, kwargs] w s y fun e s => ReadP o "call_args" w s y fun c s =>
  ReadP o "_format_mock_call_signature" w s y fun f s => Splat c w s y fun l s => Called f l [] w s y fun a s => Str n w s y fun t s => Str e w s y fun e s => Str a w s y fun a s =>
    y = (.ok (.str (cs "expected " ++ (t ++ (cs " not found.\nExpected: " ++ (e ++ (cs "\n  Actual: " ++ a)))))), s)
theorem failText_iff {o a k n w s y} : FailTextAt o a k n w s y ↔ y = failText o a k n w s := by
  unfold FailTextAt failText; rw [one_iff fun _ => arg_iff]; simp only [bind_run]
  exact meth_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => splat_iff fun _ _ => called_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => Iff.rfl

/-! ### _get_call_signature_from_name (:879-909) -/
/-- `t.replace('()', '')` -/
def noParens : T → T | 40 :: 41 :: r => noParens r | c :: r => c :: noParens r | [] => []
inductive NoParens : T → T → Prop
  | nil : NoParens [] []
  | drop {r x} : NoParens r x → NoParens (cs "()" ++ r) x
  | keep {c r x} : ¬(∃ q, c :: r = cs "()" ++ q) → NoParens r x → NoParens (c :: r) (c :: x)
theorem noParens_ok : ∀ t, NoParens t (noParens t)
  | [] => .nil
  | [c] => by
    have e : noParens [c] = [c] := by unfold noParens; split <;> first | (next h => cases h) | (next h => cases h; rfl) | rfl
    rw [e]; exact .keep (fun ⟨q, h⟩ => by cases h) .nil
  | c :: d :: r => by
    by_cases h : c = 40 ∧ d = 41
    · obtain ⟨rfl, rfl⟩ := h; exact .drop (noParens_ok r)
    · have e : noParens (c :: d :: r) = c :: noParens (d :: r) := by rw [noParens]; intro r' h1 h2; cases h2; exact h ⟨h1, rfl⟩
      rw [e]; exact .keep (fun ⟨q, p⟩ => h (by cases p; exact ⟨rfl, rfl⟩)) (noParens_ok (d :: r))
theorem noParens_one {t x} (h : NoParens t x) : x = noParens t := by
  induction h with
  | nil => rfl
  | drop _ ih => rw [ih]; rfl
  | @keep c r x n _ ih =>
    rw [ih, noParens]; intro r' h1 h2; subst h1 h2; exact n ⟨r', rfl⟩
theorem noParens_iff {t x} : NoParens t x ↔ x = noParens t := ⟨noParens_one, fun h => h ▸ noParens_ok t⟩
/-- name.replace('()', '').split('.'); an object is asked for both. -/
def partsOf (v : V) : M V := match v with
  | .str t => return V.list ((splitC 46 (noParens t)).map .str)
  | v => do meth (← meth v "replace" [st "()", st ""]) "split" [st "."]
def PartsOf (v : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := match v with
  | .str t => ∀ u, NoParens t u → K (V.list ((splitC 46 u).map .str)) s
  | v => Meth v "replace" [.str (cs "()"), .str []] w s y fun r s => Meth r "split" [.str (cs ".")] w s y K
theorem partsOf_iff {v w s y K} {k : V → S → R V} (h : ∀ l s, K l s ↔ y = k l s) : PartsOf v w s y K ↔ y = Then (partsOf v w s) k := by
  cases v with
  | str t => exact (one_iff fun _ => noParens_iff).trans (h _ _)
  | _ => unfold PartsOf partsOf; simp only [bind_run, then_then]; exact meth_iff fun _ _ => meth_iff h
/-- The loop: the children that are looked into, and sig -/
def sigDown : V → V → List V → M V
  | _, sig, [] => return sig
  | children, sig, n :: l => do
    let c ← meth children "get" [n]
    if c = .none then return sig else if (← isA "isinstance" [c, cls "_SpecState"]) = true then return sig
    else do let c ← call "_extract_mock" [c]; let k ← readP c "_mock_children"; sigDown k (← readP c "_spec_signature") l
def SigDown (w : World) (y : R V) : V → V → List V → S → Prop
  | _, sig, [], s => y = (.ok sig, s)
  | children, sig, n :: l, s => Meth children "get" [n] w s y fun c s => (c = .none → y = (.ok sig, s)) ∧ (¬c = .none → IsA "isinstance" [c, .meth (cs "_SpecState")] w s y fun b s => (b = true → y = (.ok sig, s)) ∧
    (¬b = true → On (w.ask "_extract_mock" [c] s) y fun c s => ReadP c "_mock_children" w s y fun k s => ReadP c "_spec_signature" w s y fun g s => SigDown w y k g l s))
theorem sigDown_iff {w y} : ∀ {l k g s}, SigDown w y k g l s ↔ y = sigDown k g l w s
  | [], _, _, _ => Iff.rfl
  | n :: l, _, _, _ => by unfold SigDown sigDown; simp only [bind_run, ite_run]; exact meth_iff fun _ _ => if_iff Iff.rfl (isA_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => sigDown_iff))
def sigNamed (o name : V) : M V := do
  if (← truthM name) = true then do let l ← partsOf name; let c ← readP o "_mock_children"; sigDown c .none (← iterM l) else readP o "_spec_signature"
def SigNamedAt (o name : V) (w : World) (s : S) (y : R V) : Prop := Truth name w s y fun b s =>
  (b = true → PartsOf name w s y fun l s => ReadP o "_mock_children" w s y fun c s => Iter l w s y fun l s => SigDown w y c .none l s) ∧ (¬b = true → ReadP o "_spec_signature" w s y fun v s => y = (.ok v, s))
theorem readP_last {o n w s} {y : R V} : (ReadP o n w s y fun v s => y = (.ok v, s)) ↔ y = readP o n w s := by
  have := readP_iff (o := o) (n := n) (w := w) (s := s) (y := y) (K := fun v s => y = (.ok v, s)) (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl
  rwa [then_pure] at this
theorem sigNamed_iff {o n w s y} : SigNamedAt o n w s y ↔ y = sigNamed o n w s := by
  unfold SigNamedAt sigNamed; simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff (partsOf_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => sigDown_iff) readP_last

/-! ### _call_matcher (:912-937) -/
/-- `bound = sig.bind(*args, **kwargs); call(name, bound.args, bound.kwargs)` -/
def bindCall (sig n a b : V) : M V := do
  let f ← readP sig "bind"
  match namesOf b with
  | none => raise badShape
  | some kw => do let l ← splat a; let r ← callV f l kw; let x ← readP r "args"; let z ← readP r "kwargs"; call "call" [n, x, z]
def BindCall (sig n a b : V) (w : World) (s : S) (r : R V) : Prop := ReadP sig "bind" w s r fun f s => (∀ kw, namesOf b = some kw → Splat a w s r fun l s => Called f l kw w s r fun c s =>
  ReadP c "args" w s r fun x s => ReadP c "kwargs" w s r fun z s => r = w.ask "call" [n, x, z] s) ∧ (namesOf b = none → r = (.error badShape, s))
theorem bindCall_iff {g n a b w s r} : BindCall g n a b w s r ↔ r = bindCall g n a b w s := by
  unfold BindCall bindCall; rw [bind_run]; refine readP_iff fun f s => opt_iff.trans ?_
  cases namesOf b with
  | none => exact Iff.rfl
  | some kw => simp only [bind_run]; exact splat_iff fun _ _ => called_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => Iff.rfl
/-- With the signature: the call itself without one; else it is bound, and a TypeError is the answer, not raised. -/
def matchWith (k sig : V) : M V := if sig = .none then return k else itemsOr k fun l => match l with
  | [a, b] => tryX (bindCall sig (st "") a b) ["TypeError"] fun e => return excObj e
  | l => do let t ← three k l; tryX (bindCall sig t.1 t.2.1 t.2.2) ["TypeError"] fun e => return excObj e
def MatchWith (k sig : V) (w : World) (s : S) (y : R V) : Prop := (sig = .none → y = (.ok k, s)) ∧ (¬sig = .none → ItemsOr k s y fun l =>
  let go := fun n a b => ∀ r, BindCall sig n a b w s r → Or r ["TypeError"] y (fun e s => y = (.ok (excObj e), s)) fun v s => y = (.ok v, s)
  (∀ a b, l = [a, b] → go (.str []) a b) ∧ ((∀ a b, l ≠ [a, b]) → Three k l s y go))
theorem matchWith_iff {k g w s y} : MatchWith k g w s y ↔ y = matchWith k g w s := by
  have go : ∀ n a b, (∀ r, BindCall g n a b w s r → Or r ["TypeError"] y (fun e s => y = (.ok (excObj e), s)) fun v s => y = (.ok v, s)) ↔ y = tryX (bindCall g n a b) ["TypeError"] (fun e => return excObj e) w s := fun n a b => by
    rw [one_iff fun _ => bindCall_iff, try_run]; exact or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  unfold MatchWith matchWith; rw [ite_run]; refine if_iff Iff.rfl (itemsOr_iff fun l => ?_)
  split
  · next a b => exact Iff.trans ⟨fun h => h.1 a b rfl, fun h => ⟨fun _ _ q => (by cases q; exact h), fun q => absurd rfl (q a b)⟩⟩ (go _ _ _)
  · next n =>
    refine Iff.trans ⟨fun h => h.2 fun a b q => n a b q, fun h => ⟨fun a b q => absurd q (n a b), fun _ => h⟩⟩ ?_
    rw [bind_run]; exact three_iff fun _ _ _ => go _ _ _
def matcher (o k : V) : M V := do
  if (← isA "isinstance" [k, cls "tuple"]) = true then itemsOr k fun l =>
    if 2 < l.length then do let f ← readP o "_get_call_signature_from_name"; matchWith k (← callV f (l.take 1)) else do matchWith k (← readP o "_spec_signature")
  else do matchWith k (← readP o "_spec_signature")
def MatcherAt (o k : V) (w : World) (s : S) (y : R V) : Prop := IsA "isinstance" [k, .meth (cs "tuple")] w s y fun b s =>
  (b = true → ItemsOr k s y fun l => (2 < l.length → ReadP o "_get_call_signature_from_name" w s y fun f s => Called f (l.take 1) [] w s y fun g s => MatchWith k g w s y) ∧ (¬2 < l.length → ReadP o "_spec_signature" w s y fun g s => MatchWith k g w s y)) ∧
  (¬b = true → ReadP o "_spec_signature" w s y fun g s => MatchWith k g w s y)
theorem matcher_iff {o k w s y} : MatcherAt o k w s y ↔ y = matcher o k w s := by
  unfold MatcherAt matcher; simp only [bind_run, ite_run]
  refine isA_iff fun _ _ => if_iff (itemsOr_iff fun l => ?_) (readP_iff fun _ _ => matchWith_iff)
  simp only [bind_run, ite_run]; exact if_iff (readP_iff fun _ _ => called_iff fun _ _ => matchWith_iff) (readP_iff fun _ _ => matchWith_iff)

/-! ### The asserts on the number of calls (:939-965, 989-998) -/
/-- `a == n` for a number n, for its truth -/
def isNum (a : V) (n : Int) : M Bool := do truthM (← eqM a (.int n))
def IsNumb {β : Type} (a : V) (n : Int) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Compared a (.int n) w s y fun b s => Truth b w s y K
/-- "Expected '%s' ... Called %s times.%s" % (a, b, c), where the compiler makes an f-string of it: the text of each thing is taken before the next one is looked for. -/
def countX (a b : String) (o : V) : M V := do
  let n ← strM (← mockName o); let c ← strM (← readP o "call_count"); let r ← strM (← meth o "_calls_repr")
  raise (failT (cs a ++ (n ++ (cs b ++ (c ++ (cs " times." ++ r))))))
def CountX (a b : String) (o : V) (w : World) (s : S) (y : R V) : Prop := MockName o w s y fun n s => Str n w s y fun n s => ReadP o "call_count" w s y fun c s => Str c w s y fun c s => Meth o "_calls_repr" [] w s y fun r s => Str r w s y fun r s =>
  y = (.error (builtinX "AssertionError" [] (cs a ++ (n ++ (cs b ++ (c ++ (cs " times." ++ r)))))), s)
theorem countX_iff {a b o w s y} : CountX a b o w s y ↔ y = countX a b o w s := by
  unfold CountX countX; simp only [bind_run]; exact mockName_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => meth_iff fun _ _ => str_iff fun _ _ => Iff.rfl
def notCalled (o : V) : M V := do
  if (← truthM (← neM (← readP o "call_count") (.int 0))) = true then countX "Expected '" "' to not have been called. Called " o else return .none
def NotCalledAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "call_count" w s y fun c s => NotSame c (.int 0) w s y fun b s => Truth b w s y fun b s =>
  (b = true → CountX "Expected '" "' to not have been called. Called " o w s y) ∧ (¬b = true → y = (.ok .none, s))
theorem notCalled_iff {o w s y} : NotCalledAt o w s y ↔ y = notCalled o w s := by unfold NotCalledAt notCalled; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff countX_iff Iff.rfl
def calledOne (o : V) : M V := do
  if (← isNum (← readP o "call_count") 0) = true then do raise (failT (cs "Expected '" ++ ((← oneS (← mockName o)) ++ cs "' to have been called."))) else return .none
def CalledOneAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "call_count" w s y fun c s => IsNumb c 0 w s y fun b s =>
  (b = true → MockName o w s y fun n s => OneS n w s y fun t s => y = (.error (builtinX "AssertionError" [] (cs "Expected '" ++ (t ++ cs "' to have been called."))), s)) ∧ (¬b = true → y = (.ok .none, s))
theorem isNumb_iff {β : Type} {a n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : IsNumb a n w s y K ↔ y = Then (isNum a n w s) k := by unfold IsNumb isNum; rw [bind_run, then_then]; exact compared_iff fun _ _ => truth_iff h
theorem calledOne_iff {o w s y} : CalledOneAt o w s y ↔ y = calledOne o w s := by
  unfold CalledOneAt calledOne; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => isNumb_iff fun _ _ => if_iff (mockName_iff fun _ _ => oneS_iff fun _ _ => Iff.rfl) Iff.rfl
def calledOnce (o : V) : M V := do
  if (← isNum (← readP o "call_count") 1) = true then return .none else countX "Expected '" "' to have been called once. Called " o
def CalledOnceAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "call_count" w s y fun c s => IsNumb c 1 w s y fun b s =>
  (b = true → y = (.ok .none, s)) ∧ (¬b = true → CountX "Expected '" "' to have been called once. Called " o w s y)
theorem calledOnce_iff {o w s y} : CalledOnceAt o w s y ↔ y = calledOnce o w s := by unfold CalledOnceAt calledOnce; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => isNumb_iff fun _ _ => if_iff Iff.rfl countX_iff
def onceWith (o : V) (args : List V) (kw : Names) : M V := do
  if (← isNum (← readP o "call_count") 1) = true then methK o "assert_called_with" args kw else countX "Expected '" "' to be called once. Called " o
def OnceWithAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "call_count" w s y fun c s => IsNumb c 1 w s y fun b s =>
  (b = true → MethK o "assert_called_with" args kw w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → CountX "Expected '" "' to be called once. Called " o w s y)
theorem onceWith_iff {o a k w s y} : OnceWithAt o a k w s y ↔ y = onceWith o a k w s := by
  unfold OnceWithAt onceWith; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => isNumb_iff fun _ _ => if_iff passOn_iff countX_iff

/-! ### assert_called_with and assert_any_call (:967-986, 1046-1059) -/
/-- `self._call_matcher(_Call((args, kwargs), two=True))` -/
def expectedOf (o : V) (args : List V) (kw : Names) : M V := do let f ← readP o "_call_matcher"; let k ← call "_Call" [V.list [V.list args, dictV kw]] [(cs "two", .bool true)]; callV f [k]
def ExpectedOf (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ReadP o "_call_matcher" w s y fun f s => On (w.ask "_Call" [.cons (V.list args) (.cons (dictV kw) .nil)] s [(cs "two", .bool true)]) y fun k s => Called f [k] [] w s y K
theorem expectedOf_iff {o a b w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ExpectedOf o a b w s y K ↔ y = Then (expectedOf o a b w s) k := by
  unfold ExpectedOf expectedOf; simp only [bind_run, then_then]; exact readP_iff fun _ _ => on_iff fun _ _ => called_iff h
/-- `e if isinstance(e, Exception) else None` -/
def causeOf (e : V) : M V := do if (← isExcept e) = true then return e else return .none
def CauseOf (e : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := IsExcept e w s y fun b s => (b = true → K e s) ∧ (¬b = true → K .none s)
theorem causeOf_iff {e w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : CauseOf e w s y K ↔ y = Then (causeOf e w s) k := by
  unfold CauseOf causeOf; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact isExcept_iff fun _ _ => if_iff (h _ _) (h _ _)
def calledWith (o : V) (args : List V) (kw : Names) : M V := do
  if (← readP o "call_args") = .none then do
    let t ← strM (← meth o "_format_mock_call_signature" [V.list args, dictV kw])
    raise (failT (cs "expected call not found.\nExpected: " ++ (t ++ cs "\n  Actual: not called.")))
  else do
    let e ← expectedOf o args kw
    let f ← readP o "_call_matcher"
    let a ← callV f [← readP o "call_args"]
    if (← truthM (← neM a e)) = true then do
      let c ← causeOf e
      let t ← text (← meth o "_format_mock_failure_message" [V.list args, dictV kw])
      raiseFrom t c
    else return .none
def CalledWithAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "call_args" w s y fun c s =>
  (c = .none → Meth o "_format_mock_call_signature" [V.list args, dictV kw] w s y fun t s => Str t w s y fun t s => y = (.error (builtinX "AssertionError" [] (cs "expected call not found.\nExpected: " ++ (t ++ cs "\n  Actual: not called."))), s)) ∧
  (¬c = .none → ExpectedOf o args kw w s y fun e s => ReadP o "_call_matcher" w s y fun f s => ReadP o "call_args" w s y fun c s => Called f [c] [] w s y fun a s => NotSame a e w s y fun b s => Truth b w s y fun b s =>
    (b = true → CauseOf e w s y fun c s => Meth o "_format_mock_failure_message" [V.list args, dictV kw] w s y fun t s => IsText t s y fun t => RaisedFrom t c s y) ∧ (¬b = true → y = (.ok .none, s)))
theorem calledWith_iff {o a k w s y} : CalledWithAt o a k w s y ↔ y = calledWith o a k w s := by
  unfold CalledWithAt calledWith; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => if_iff (meth_iff fun _ _ => str_iff fun _ _ => Iff.rfl) (expectedOf_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ =>
    if_iff (causeOf_iff fun _ _ => meth_iff fun _ _ => isText_iff fun _ => raisedFrom_iff) Iff.rfl)
/-- `[self._call_matcher(c) for c in l]` -/
def matchAll (o : V) : List V → M (List V) | [] => return [] | c :: l => do let r ← meth o "_call_matcher" [c]; return r :: (← matchAll o l)
def MatchAll (o : V) (w : World) (y : R V) : List V → (List V → S → Prop) → S → Prop | [], K, s => K [] s | c :: l, K, s => Meth o "_call_matcher" [c] w s y fun r s => MatchAll o w y l (fun q s => K (r :: q) s) s
theorem matchAll_iff {o w y} : ∀ {l K} {k : List V → S → R V} {s}, (∀ v s, K v s ↔ y = k v s) → (MatchAll o w y l K s ↔ y = Then (matchAll o l w s) k)
  | [], _, _, _, h => h _ _
  | c :: l, _, _, _, h => by unfold MatchAll matchAll; simp only [bind_run, then_then, pure_run, then_ok]; exact meth_iff fun _ _ => matchAll_iff fun _ _ => h _ _
def anyCalled (o : V) (args : List V) (kw : Names) : M V := do
  let e ← expectedOf o args kw
  let c ← causeOf e
  let a ← matchAll o (← iterM (← readP o "call_args_list"))
  let bad ← (do if (← truthM c) = true then return true else do let l ← call "_AnyComparer" [listV a]; return !(← isA "in" [e, l]) : M Bool)
  if bad = true then do
    let t ← oneS (← meth o "_format_mock_call_signature" [V.list args, dictV kw])
    raiseFrom (t ++ cs " call not found") c
  else return .none
def AnyCalledAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ExpectedOf o args kw w s y fun e s => CauseOf e w s y fun c s => ReadP o "call_args_list" w s y fun l s => Iter l w s y fun l s => MatchAll o w y l (fun a s =>
  let fail := fun s => Meth o "_format_mock_call_signature" [V.list args, dictV kw] w s y fun t s => OneS t w s y fun t s => RaisedFrom (t ++ cs " call not found") c s y
  Truth c w s y fun b s => (b = true → fail s) ∧ (¬b = true → On (w.ask "_AnyComparer" [listV a] s) y fun l s => IsA "in" [e, l] w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → fail s))) s
theorem anyCalled_iff {o a k w s y} : AnyCalledAt o a k w s y ↔ y = anyCalled o a k w s := by
  unfold AnyCalledAt anyCalled; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, if_true]
  have fail : ∀ c s, (Meth o "_format_mock_call_signature" [V.list a, dictV k] w s y fun t s => OneS t w s y fun t s => RaisedFrom (t ++ cs " call not found") c s y) ↔
    y = Then (meth o "_format_mock_call_signature" [V.list a, dictV k] w s) fun t s => Then (oneS t w s) fun t s => raiseFrom (t ++ cs " call not found") c w s := fun c s => meth_iff fun _ _ => oneS_iff fun _ _ => raisedFrom_iff
  refine expectedOf_iff fun _ _ => causeOf_iff fun c _ => readP_iff fun _ _ => iter_iff fun _ _ => matchAll_iff fun _ _ => truth_iff fun _ _ => if_iff (fail _ _) (on_iff fun _ _ => isA_iff fun b s => ?_)
  cases b
  · exact Iff.trans ⟨fun l => l.2 (by decide), fun l => ⟨fun q => (by cases q), fun _ => l⟩⟩ (fail c s)
  · exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd rfl q⟩⟩

/-! ### assert_has_calls (:1001-1043) -/
/-- The same in a generator expression, where a StopIteration becomes a RuntimeError -/
def matchGen (o : V) : List V → M (List V) | [] => return [] | c :: l => do let r ← noStopM (meth o "_call_matcher" [c]); return r :: (← matchGen o l)
def MatchGen (o : V) (w : World) (y : R V) : List V → (List V → S → Prop) → S → Prop
  | [], K, s => K [] s
  | c :: l, K, s => ∀ r, (Meth o "_call_matcher" [c] w s r fun v s => r = (.ok v, s)) → ∀ x, NoStop r x → On x y fun r s => MatchGen o w y l (fun q s => K (r :: q) s) s
theorem meth_last {o n a w s} {y : R V} : (Meth o n a w s y fun v s => y = (.ok v, s)) ↔ y = meth o n a w s := by
  have := meth_iff (o := o) (n := n) (a := a) (w := w) (s := s) (y := y) (K := fun v s => y = (.ok v, s)) (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl
  rwa [then_pure] at this
theorem matchGen_iff {o w y} : ∀ {l K} {k : List V → S → R V} {s}, (∀ v s, K v s ↔ y = k v s) → (MatchGen o w y l K s ↔ y = Then (matchGen o l w s) k)
  | [], _, _, _, h => h _ _
  | c :: l, _, _, _, h => by
    unfold MatchGen matchGen; simp only [bind_run, then_then, pure_run, then_ok]; rw [one_iff fun _ => meth_last, one_iff fun _ => noStop_iff]
    exact on_iff fun _ _ => matchGen_iff fun _ _ => h _ _
/-- `next((e for e in l if isinstance(e, Exception)), None)` -/
def firstExc : List V → M V | [] => return .none | e :: l => do if (← noStopM (isExcept e)) = true then return e else firstExc l
def FirstExc (w : World) (y : R V) (K : V → S → Prop) : List V → S → Prop
  | [], s => K .none s
  | e :: l, s => ∀ r : R Bool, (IsExcept e w s r fun b s => r = (.ok b, s)) → ∀ x, NoStop r x → On x y fun b s => (b = true → K e s) ∧ (¬b = true → FirstExc w y K l s)
theorem isExcept_last {e w s} {y : R Bool} : (IsExcept e w s y fun v s => y = (.ok v, s)) ↔ y = isExcept e w s := by
  have := isExcept_iff (e := e) (w := w) (s := s) (y := y) (K := fun v s => y = (.ok v, s)) (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl
  rwa [then_pure] at this
theorem firstExc_iff {w y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l s}, FirstExc w y K l s ↔ y = Then (firstExc l w s) k
  | [], _ => h _ _
  | c :: l, _ => by
    unfold FirstExc firstExc; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; rw [one_iff fun _ => isExcept_last, one_iff fun _ => noStop_iff]
    exact on_iff fun _ _ => if_iff (h _ _) (firstExc_iff h)
/-- `[e if isinstance(e, Exception) else None for e in l]` -/
def causes : List V → M (List V) | [] => return [] | e :: l => do let c ← causeOf e; return c :: (← causes l)
def Causes (w : World) (y : R V) : List V → (List V → S → Prop) → S → Prop | [], K, s => K [] s | e :: l, K, s => CauseOf e w s y fun c s => Causes w y l (fun q s => K (c :: q) s) s
theorem causes_iff {w y} : ∀ {l K} {k : List V → S → R V} {s}, (∀ v s, K v s ↔ y = k v s) → (Causes w y l K s ↔ y = Then (causes l w s) k)
  | [], _, _, _, h => h _ _
  | c :: l, _, _, _, h => by unfold Causes causes; simp only [bind_run, then_then, pure_run, then_ok]; exact causeOf_iff fun _ _ => causes_iff fun _ _ => h _ _
/-- `l.remove(k)`: what is left, or None when k is not in it; each member is compared with k, and the first that is k or equal to it goes. -/
def removed (k : V) : List V → List V → M V | _, [] => return .none | seen, a :: l => do if (← memberEq a k) = true then return V.list (seen ++ l) else removed k (seen ++ [a]) l
def RemovedAt (k : V) (w : World) (y : R V) : List V → List V → S → Prop | _, [], s => y = (.ok .none, s) | seen, a :: l, s => MemberEq a k w s y fun b s => (b = true → y = (.ok (V.list (seen ++ l)), s)) ∧ (¬b = true → RemovedAt k w y (seen ++ [a]) l s)
theorem removed_iff {k w y} : ∀ {l seen s}, RemovedAt k w y seen l s ↔ y = removed k seen l w s
  | [], _, _ => Iff.rfl
  | a :: l, _, _ => by unfold RemovedAt removed; simp only [bind_run, ite_run]; exact memberEq_iff fun _ _ => if_iff Iff.rfl removed_iff
/-- `try: all_calls.remove(kall) except ValueError: not_found.append(kall)` for each: a ValueError of == counts as not found too. The pair is (not_found, all_calls). -/
def missing : List V → List V → List V → M (List V × List V) | [], nf, all => return (nf, all) | k :: l, nf, all => do
  let r ← tryX (removed k [] all) ["ValueError"] fun _ => return .none
  if r = .none then missing l (nf ++ [k]) all else missing l nf (r.members.getD [])
def Missing (w : World) (y : R V) (K : List V → List V → S → Prop) : List V → List V → List V → S → Prop
  | [], nf, all, s => K nf all s
  | k :: l, nf, all, s => ∀ r, RemovedAt k w r [] all s → Or r ["ValueError"] y (fun _ s => Missing w y K l (nf ++ [k]) all s) fun v s => (v = .none → Missing w y K l (nf ++ [k]) all s) ∧ (¬v = .none → Missing w y K l nf (v.members.getD []) s)
theorem missing_iff {w y K} {k : List V × List V → S → R V} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : ∀ {l nf all s}, Missing w y K l nf all s ↔ y = Then (missing l nf all w s) k
  | [], _, _, _ => h _ _ _
  | c :: l, nf, all, s => by
    unfold Missing missing; rw [one_iff fun _ => removed_iff]; simp only [bind_run, ite_run, then_then, then_ite, try_run, then_else, pure_run, then_ok, if_true]
    exact or_iff (fun _ _ => missing_iff h) fun _ _ => if_iff (missing_iff h) (missing_iff h)
def tupleText (l : List T) : T := match l with | [a] => cs "(" ++ (a ++ cs ",)") | l => cs "(" ++ (commas l ++ cs ")")
def listText' (l : List T) : T := cs "[" ++ (commas l ++ cs "]")
def orderX (o calls : V) (e : List V) (c : V) : M V := do
  let p ← (do if c = .none then return cs "Calls not found." else do let l ← reprs (← causes e); return cs "Error processing expected calls.\nErrors: " ++ listText' l : M T)
  let x ← shown (← call "_CallList" [calls])
  let z ← shown (← call "safe_repr" [← readP o "mock_calls"])
  raiseFrom (p ++ (cs "\nExpected: " ++ (x ++ (cs "\n  Actual: " ++ z)))) c
def OrderX (o calls : V) (e : List V) (c : V) (w : World) (s : S) (y : R V) : Prop :=
  let rest := fun (p : T) s => On (w.ask "_CallList" [calls] s) y fun x s => Shown x w s y fun x s => ReadP o "mock_calls" w s y fun z s => On (w.ask "safe_repr" [z] s) y fun z s => Shown z w s y fun z s =>
    RaisedFrom (p ++ (cs "\nExpected: " ++ (x ++ (cs "\n  Actual: " ++ z)))) c s y
  (c = .none → rest (cs "Calls not found.") s) ∧ (¬c = .none → Causes w y e (fun l s => Reprs w y l (fun l s => rest (cs "Error processing expected calls.\nErrors: " ++ (cs "[" ++ (commas l ++ cs "]"))) s) s) s)
theorem orderX_iff {o k e c w s y} : OrderX o k e c w s y ↔ y = orderX o k e c w s := by
  unfold OrderX orderX; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (on_iff fun _ _ => shown_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => shown_iff fun _ _ => raisedFrom_iff)
    (causes_iff fun _ _ => reprs_iff fun _ _ => on_iff fun _ _ => shown_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => shown_iff fun _ _ => raisedFrom_iff)
def hasCalls (o calls : V) (anyOrder : Option V) : M V := do
  let e ← matchAll o (← iterM calls)
  let c ← firstExc e
  let l ← matchGen o (← iterM (← readP o "mock_calls"))
  let all ← call "_CallList" [listV l]
  if (← truthM (dflt anyOrder (.bool false))) = true then do
    let r ← missing e [] (← iterM all)
    if r.1 = [] then return .none else do
      let n ← reprM (← mockName o); let a ← reprs r.1; let b ← reprs r.2
      raiseFrom (n ++ (cs " does not contain all of " ++ (tupleText a ++ (cs " in its call list, found " ++ (listText' b ++ cs " instead"))))) c
  else do if (← isA "in" [listV e, all]) = true then return .none else orderX o calls e c
def TupleText (l : List T) (t : T) : Prop := (∀ a, l = [a] → t = cs "(" ++ (a ++ cs ",)")) ∧ ((∀ a, l ≠ [a]) → t = cs "(" ++ (commas l ++ cs ")"))
theorem tupleText_iff {l t} : TupleText l t ↔ t = tupleText l := by
  unfold TupleText tupleText; split
  · next a => exact ⟨fun h => h.1 _ rfl, fun h => ⟨fun _ q => (by cases q; exact h), fun q => absurd rfl (q a)⟩⟩
  · next n => exact ⟨fun h => h.2 fun a q => n a q, fun h => ⟨fun a q => absurd q (n a), fun _ => h⟩⟩
def HasCallsAt (o calls : V) (anyOrder : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg anyOrder (.bool false) g → Iter calls w s y fun l s => MatchAll o w y l (fun e s => FirstExc w y (fun c s =>
  ReadP o "mock_calls" w s y fun m s => Iter m w s y fun m s => MatchGen o w y m (fun l s => On (w.ask "_CallList" [listV l] s) y fun all s => Truth g w s y fun b s =>
    (b = true → Iter all w s y fun q s => Missing w y (fun nf left s => (nf = [] → y = (.ok .none, s)) ∧ (¬nf = [] → MockName o w s y fun n s => Repr n w s y fun n s => Reprs w y nf (fun a s => Reprs w y left (fun b s =>
      ∀ t, TupleText a t → RaisedFrom (n ++ (cs " does not contain all of " ++ (t ++ (cs " in its call list, found " ++ ((cs "[" ++ (commas b ++ cs "]")) ++ cs " instead"))))) c s y) s) s)) e [] q s) ∧
    (¬b = true → IsA "in" [listV e, all] w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → OrderX o calls e c w s y))) s) e s) s
theorem hasCalls_iff {o k g w s y} : HasCallsAt o k g w s y ↔ y = hasCalls o k g w s := by
  unfold HasCallsAt hasCalls; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]
  refine iter_iff fun _ _ => matchAll_iff fun _ _ => firstExc_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => matchGen_iff fun _ _ => on_iff fun _ _ => truth_iff fun _ _ =>
    if_iff (iter_iff fun _ _ => missing_iff fun _ _ _ => if_iff Iff.rfl (mockName_iff fun _ _ => repr_iff fun _ _ => reprs_iff fun _ _ => reprs_iff fun _ _ => ?_)) (isA_iff fun _ _ => if_iff Iff.rfl orderX_iff)
  rw [one_iff fun _ => tupleText_iff]; exact raisedFrom_iff

/-! ### _AnyComparer.__contains__ (:1121-1135) -/
/-- `a == b` -/
def eqB (a b : V) : M V := if bareV a = true ∧ bareV b = true then return .bool (sameV a b) else call "==" [a, b]
def EqB (a b : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (bareV a = true ∧ bareV b = true → K (.bool (sameV a b)) s) ∧ (¬(bareV a = true ∧ bareV b = true) → On (w.ask "==" [a, b] s) y K)
theorem eqB_iff {a b w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : EqB a b w s y K ↔ y = Then (eqB a b w s) k := by unfold EqB eqB; rw [ite_run, then_ite]; exact if_iff (h _ _) (on_iff h)
/-- `[expected == actual for expected, actual in zip(item, _call)]`: all of them are asked. -/
def eqs : List V → List V → M (List V) | a :: l, b :: r => do let e ← eqB a b; return e :: (← eqs l r) | _, _ => return []
def Eqs (w : World) (y : R V) : List V → List V → (List V → S → Prop) → S → Prop | a :: l, b :: r, K, s => EqB a b w s y fun e s => Eqs w y l r (fun q s => K (e :: q) s) s | _, _, K, s => K [] s
theorem eqs_iff {w y} : ∀ {l r K} {k : List V → S → R V} {s}, (∀ v s, K v s ↔ y = k v s) → (Eqs w y l r K s ↔ y = Then (eqs l r w s) k)
  | _ :: _, _ :: _, _, _, _, h => by unfold Eqs eqs; simp only [bind_run, then_then, pure_run, then_ok]; exact eqB_iff fun _ _ => eqs_iff fun _ _ => h _ _
  | [], _, _, _, _, h => by unfold Eqs eqs; exact h _ _
  | _ :: _, [], _, _, _, h => by unfold Eqs eqs; exact h _ _
/-- `all(l)` -/
def allTrue : List V → M Bool | [] => return true | a :: l => do if (← truthM a) = true then allTrue l else return false
def AllTrue (w : World) (y : R V) (K : Bool → S → Prop) : List V → S → Prop | [], s => K true s | a :: l, s => Truth a w s y fun b s => (b = true → AllTrue w y K l s) ∧ (¬b = true → K false s)
theorem allTrue_iff {w y K} {k : Bool → S → R V} (h : ∀ b s, K b s ↔ y = k b s) : ∀ {l s}, AllTrue w y K l s ↔ y = Then (allTrue l w s) k
  | [], _ => h _ _
  | a :: l, _ => by unfold AllTrue allTrue; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact truth_iff fun _ _ => if_iff (allTrue_iff h) (h _ _)
/-- The class of an exception that has a number (excV) -/
def excClass (v : V) : Option T := match v with | .dict _ => (asX v).bind fun e => e.mro.head? | _ => none
def noLenX (c : T) : X := typeX (cs "object of type '" ++ ((UnicodeObj.CodecsPy.cutUtf8 200 (c.map Char.ofNat)).map Char.toNat ++ cs "' has no len()"))
/-- `len(v)`: an exception has none. -/
def lenE (v : V) : M Int := match excClass v with | some c => raise (noLenX c) | none => lenM v
def LenE (v : V) (w : World) (s : S) (y : R V) (K : Int → S → Prop) : Prop :=
  (∀ c, excClass v = some c → y = (.error (builtinX "TypeError" [] (cs "object of type '" ++ ((UnicodeObj.CodecsPy.cutUtf8 200 (c.map Char.ofNat)).map Char.toNat ++ cs "' has no len()"))), s)) ∧ (excClass v = none → Len v w s y K)
theorem lenE_iff {v w s y K} {k : Int → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : LenE v w s y K ↔ y = Then (lenE v w s) k := by
  unfold LenE lenE; rw [opt_iff]; cases excClass v with
  | none => exact len_iff h
  | some c => exact Iff.rfl
/-- item in self, where l is what self has in it -/
def anyHas (item : V) : List V → M V
  | [] => return .bool false
  | c :: l => do
    let n ← lenE item; let m ← lenE c
    if n = m then do
      let a ← iterM item; let b ← iterM c
      if (← allTrue (← eqs a b)) = true then return .bool true else anyHas item l
    else raise (failT [])
def AnyHasAt (item : V) (w : World) (y : R V) : List V → S → Prop
  | [], s => y = (.ok (.bool false), s)
  | c :: l, s => LenE item w s y fun n s => LenE c w s y fun m s => (n = m → Iter item w s y fun a s => Iter c w s y fun b s => Eqs w y a b (fun e s => AllTrue w y (fun b s => (b = true → y = (.ok (.bool true), s)) ∧ (¬b = true → AnyHasAt item w y l s)) e s) s) ∧
    (¬n = m → y = (.error (builtinX "AssertionError" [] []), s))
theorem anyHas_iff {i w y} : ∀ {l s}, AnyHasAt i w y l s ↔ y = anyHas i l w s
  | [], _ => Iff.rfl
  | c :: l, _ => by unfold AnyHasAt anyHas; simp only [bind_run, ite_run]; exact lenE_iff fun _ _ => lenE_iff fun _ _ => if_iff (iter_iff fun _ _ => iter_iff fun _ _ => eqs_iff fun _ _ => allTrue_iff fun _ _ => if_iff Iff.rfl anyHas_iff) Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut
