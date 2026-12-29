import PyLean.TextLibs.Ut.Threading
import PyLean.CoreLibs.InspectMod.Members

/-! Lib/unittest/mock.py:446-688, CPython 3.15.2: NonCallableMock, how a mock is made, gets its spec, is reset and configured, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### What the functions share -/
/-- `a or b` -/
def orV (a b : V) : M V := do if (← truthM a) = true then return a else return b
def OrV {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Truth a w s y fun t s => (t = true → K a s) ∧ (¬t = true → K b s)
theorem orV_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : OrV a b w s y K ↔ y = Then (orV a b w s) k := by
  unfold OrV orV; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]; exact truth_iff fun _ _ => if_iff (h _ _) (h _ _)
/-- A function whose first parameter, `who`, has no `/` behind it: this name as a keyword is an error of the call. -/
def onlyWho (f who : String) (kw : Names) (m : M V) : M V := if kw.any (fun p => decide (p.1 = cs who)) = true then raise (typeX (cs f ++ (cs "() got multiple values for argument '" ++ (cs who ++ cs "'")))) else m
def OnlyWho (f who : String) (kw : Names) (s : S) (y : R V) (K : Prop) : Prop := (kw.any (fun p => decide (p.1 = cs who)) = true → y = (.error (builtinX "TypeError" [] (cs f ++ (cs "() got multiple values for argument '" ++ (cs who ++ cs "'")))), s)) ∧ (¬kw.any (fun p => decide (p.1 = cs who)) = true → K)
theorem onlyWho_iff {f who kw m w s y} {K : Prop} (h : K ↔ y = m w s) : OnlyWho f who kw s y K ↔ y = onlyWho f who kw m w s := by unfold OnlyWho onlyWho; rw [ite_run]; exact if_iff Iff.rfl h
/-- `d[n] = v` for the object d -/
def into (d : V) (n : String) (v : V) : M V := call "[]=" [d, .str (cs n), v]
def Into {β : Type} (d : V) (n : String) (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := On (w.ask "[]=" [d, .str (cs n), v] s) y fun _ s => K s
theorem into_iff {β : Type} {d n v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : Into d n v w s y K ↔ y = Then (into d n v w s) k := on_iff h
/-- A step of the proof that a law leaves one result, with the parts of the mocks -/
macro "nc1" : tactic => `(tactic| first
  | with_reducible exact Iff.rfl
  | with_reducible refine readP_iff fun _ _ => ?_
  | with_reducible refine readN_iff fun _ _ => ?_
  | with_reducible refine into_iff fun _ _ => ?_
  | with_reducible refine put_iff fun _ _ => ?_
  | with_reducible refine isA_iff fun _ _ => ?_
  | with_reducible refine truth_iff fun _ _ => ?_
  | with_reducible refine in_iff fun _ _ => ?_
  | with_reducible refine meth_iff fun _ _ => ?_
  | with_reducible refine methK_iff fun _ _ => ?_
  | with_reducible refine called_iff fun _ _ => ?_
  | with_reducible refine orV_iff fun _ _ => ?_
  | with_reducible refine compared_iff fun _ _ => ?_
  | with_reducible refine iter_iff fun _ _ => ?_
  | with_reducible refine shown_iff fun _ _ => ?_
  | with_reducible refine repr_iff fun _ _ => ?_
  | with_reducible refine str_iff fun _ _ => ?_
  | with_reducible refine if_iff ?_ ?_
  | with_reducible refine on_iff fun _ _ => ?_
  | with_reducible refine or_iff (fun _ _ => ?_) fun _ _ => ?_
  | refine if_iff ?_ ?_
  | refine on_iff fun _ _ => ?_
  | exact Iff.rfl)
macro "nc" : tactic => `(tactic| (simp only [bind_run, ite_run, ask_run, newM_run, pure_run, raise_run, try_run, then_then, then_ite, then_else, then_ok, then_error, st, cls, me]; repeat' nc1))

/-! ### __new__, __init__ (:446-507) -/
structure NcArgs where
  spec : Option V := none
  wraps : Option V := none
  name : Option V := none
  specSet : Option V := none
  parent : Option V := none
  state : Option V := none
  newName : Option V := none
  newParent : Option V := none
  asInstance : Option V := none
  eatSelf : Option V := none
  unsafe_ : Option V := none
  kw : Names := []
/-- the class of the new mock, from its bases -/
def ncClass (c : V) (bases : List V) : M V := do
  let n ← readP c "__name__"; let d ← readP c "__doc__"
  let k ← call "type" [n, V.list bases, .dict (V.list [V.list [st "__doc__", d]])]
  meth (← call "_safe_super" [cls "NonCallableMock", c]) "__new__" [k]
def NcClass (c : V) (bases : List V) (w : World) (s : S) (y : R V) : Prop := ReadP c "__name__" w s y fun n s => ReadP c "__doc__" w s y fun d s => On (w.ask "type" [n, V.list bases, .dict (V.list [V.list [.str (cs "__doc__"), d]])] s) y fun k s =>
  On (w.ask "_safe_super" [.meth (cs "NonCallableMock"), c] s) y fun p s => Meth p "__new__" [k] w s y fun r s => y = (.ok r, s)
theorem meth_end {o n a w s} {y : R V} : Meth o n a w s y (fun r s => y = (.ok r, s)) ↔ y = meth o n a w s := by rw [meth_iff fun _ _ => Iff.rfl, then_pure]
theorem ncClass_iff {c b w s y} : NcClass c b w s y ↔ y = ncClass c b w s := by
  unfold NcClass ncClass; simp only [bind_run, st, cls]; exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => meth_end
def ncNew (c : V) (a : NcArgs) : M V := onlyWho "NonCallableMock.__new__" "cls" a.kw do
  if (← isA "issubclass" [c, cls "AsyncMockMixin"]) = true then ncClass c [c]
  else do
    let x ← orV (dflt a.specSet .none) (dflt a.spec .none)
    if x = .none then ncClass c [c]
    else if (← isA "_is_async_obj" [x]) = true then ncClass c [cls "AsyncMockMixin", c] else ncClass c [c]
def NcNewAt (c : V) (a : NcArgs) (w : World) (s : S) (y : R V) : Prop := OnlyWho "NonCallableMock.__new__" "cls" a.kw s y <| ∀ spec, Arg a.spec .none spec → ∀ specSet, Arg a.specSet .none specSet →
  IsA "issubclass" [c, .meth (cs "AsyncMockMixin")] w s y fun b s => (b = true → NcClass c [c] w s y) ∧ (¬b = true → OrV specSet spec w s y fun x s =>
    (x = .none → NcClass c [c] w s y) ∧ (¬x = .none → IsA "_is_async_obj" [x] w s y fun b s => (b = true → NcClass c [.meth (cs "AsyncMockMixin"), c] w s y) ∧ (¬b = true → NcClass c [c] w s y)))
theorem ncNew_iff {c a w s y} : NcNewAt c a w s y ↔ y = ncNew c a w s := by
  unfold NcNewAt ncNew; refine onlyWho_iff ?_; repeat rw [one_iff fun _ => arg_iff]
  simp only [bind_run, ite_run, cls]
  exact isA_iff fun _ _ => if_iff ncClass_iff (orV_iff fun _ _ => if_iff ncClass_iff (isA_iff fun _ _ => if_iff ncClass_iff ncClass_iff))

/-- What stands behind the choice of spec, spec_set and _eat_self -/
def ncInitB (o d spec specSet eat : V) (a : NcArgs) : M V := do
  let n := V.none; let parent := dflt a.parent n
  let _ ← meth o "_mock_add_spec" [spec, specSet, dflt a.asInstance (.bool false), eat]
  let _ ← into d "_mock_children" (← newM 0 (.dict .nil)); let _ ← into d "_mock_wraps" (dflt a.wraps n); let _ ← into d "_mock_delegate" n
  let _ ← into d "_mock_called" (.bool false); let _ ← into d "_mock_call_args" n; let _ ← into d "_mock_call_count" (.int 0)
  let l ← call "_CallList"; let _ ← into d "_mock_call_args_list" l; let l ← call "_CallList"; let _ ← into d "_mock_mock_calls" l
  let l ← call "_CallList"; let _ ← into d "method_calls" l; let _ ← into d "_mock_unsafe" (dflt a.unsafe_ (.bool false))
  let rest : M V := do
    let p ← call "_safe_super" [cls "NonCallableMock", o]
    let _ ← meth p "__init__" [spec, dflt a.wraps n, dflt a.name n, specSet, parent, dflt a.state n]
    return .none
  if a.kw = [] then rest else do let _ ← methK o "configure_mock" [] a.kw; rest
def ncInit (o : V) (a : NcArgs) : M V := onlyWho "NonCallableMock.__init__" "self" a.kw do
  let n := V.none; let parent := dflt a.parent n
  let d ← readP o "__dict__"
  let _ ← into d "_mock_parent" parent; let _ ← into d "_mock_name" (dflt a.name n); let _ ← into d "_mock_new_name" (dflt a.newName (st ""))
  let _ ← into d "_mock_new_parent" (if dflt a.newParent n = n then parent else dflt a.newParent n); let _ ← into d "_mock_sealed" (.bool false)
  let eat := if dflt a.eatSelf n = n then .bool (decide (parent ≠ n)) else dflt a.eatSelf n
  if dflt a.specSet n = n then ncInitB o d (dflt a.spec n) n eat a else ncInitB o d (dflt a.specSet n) (.bool true) eat a
/-- v is a unless a is None, then it is b. -/
def Instead (a b v : V) : Prop := (a = .none → v = b) ∧ (¬a = .none → v = a)
theorem instead_iff {a b v} : Instead a b v ↔ v = if a = .none then b else a := by
  unfold Instead; by_cases h : a = .none
  · rw [if_pos h]; exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun q => absurd h q⟩⟩
  · rw [if_neg h]; exact ⟨fun l => l.2 h, fun l => ⟨fun q => absurd q h, fun _ => l⟩⟩
def NcInitAt (o : V) (a : NcArgs) (w : World) (s : S) (y : R V) : Prop := OnlyWho "NonCallableMock.__init__" "self" a.kw s y <|
  ∀ spec, Arg a.spec .none spec → ∀ wraps, Arg a.wraps .none wraps → ∀ name, Arg a.name .none name → ∀ specSet, Arg a.specSet .none specSet → ∀ parent, Arg a.parent .none parent → ∀ state, Arg a.state .none state →
  ∀ newName, Arg a.newName (.str []) newName → ∀ newParent, Arg a.newParent .none newParent → ∀ asInstance, Arg a.asInstance (.bool false) asInstance → ∀ eatSelf, Arg a.eatSelf .none eatSelf → ∀ uns, Arg a.unsafe_ (.bool false) uns →
  ∀ up, Instead newParent parent up → ∀ eat, Instead eatSelf (.bool (decide (parent ≠ .none))) eat →
  ReadP o "__dict__" w s y fun d s => Into d "_mock_parent" parent w s y fun s => Into d "_mock_name" name w s y fun s => Into d "_mock_new_name" newName w s y fun s => Into d "_mock_new_parent" up w s y fun s => Into d "_mock_sealed" (.bool false) w s y fun s =>
  let Rest : V → V → Prop := fun spec specSet => Meth o "_mock_add_spec" [spec, specSet, asInstance, eat] w s y fun _ s =>
    Into d "_mock_children" (newV s 0 (.dict .nil)) w s y fun s => Into d "_mock_wraps" wraps w s y fun s => Into d "_mock_delegate" .none w s y fun s =>
    Into d "_mock_called" (.bool false) w s y fun s => Into d "_mock_call_args" .none w s y fun s => Into d "_mock_call_count" (.int 0) w s y fun s =>
    On (w.ask "_CallList" [] s) y fun l s => Into d "_mock_call_args_list" l w s y fun s => On (w.ask "_CallList" [] s) y fun l s => Into d "_mock_mock_calls" l w s y fun s =>
    On (w.ask "_CallList" [] s) y fun l s => Into d "method_calls" l w s y fun s => Into d "_mock_unsafe" uns w s y fun s =>
    let End := fun s => On (w.ask "_safe_super" [.meth (cs "NonCallableMock"), o] s) y fun p s => Meth p "__init__" [spec, wraps, name, specSet, parent, state] w s y fun _ s => y = (.ok .none, s)
    (a.kw = [] → End s) ∧ (¬a.kw = [] → MethK o "configure_mock" [] a.kw w s y fun _ s => End s)
  (specSet = .none → Rest spec .none) ∧ (¬specSet = .none → Rest specSet (.bool true))
theorem ncInit_iff {o a w s y} : NcInitAt o a w s y ↔ y = ncInit o a w s := by
  unfold NcInitAt ncInit; refine onlyWho_iff ?_; repeat rw [one_iff fun _ => arg_iff]
  repeat rw [one_iff fun _ => instead_iff]
  unfold ncInitB; nc

/-! ### _mock_add_spec, _mock_extend_spec_methods (:534-576) -/
/-- `r[1]` for a tuple, a text, None, a bool or an int; another object is asked. -/
def indexX (k : String) : X := builtinX "IndexError" ["LookupError"] (cs k ++ cs " index out of range")
def notSubX (r : V) : X := typeX (cs "'" ++ (typeName r ++ cs "' object is not subscriptable"))
def second (r : V) : M V := match r with
  | .cons _ (.cons b _) => return b
  | .nil | .cons _ .nil => raise (indexX "tuple")
  | .str (_ :: c :: _) => return .str [c]
  | .str _ => raise (indexX "string")
  | r => if plain r = true then raise (notSubX r) else call "[]" [r, .int 1]
def Second (r : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := match r with
  | .cons _ (.cons b _) => K b s
  | .nil | .cons _ .nil => y = (.error (indexX "tuple"), s)
  | .str (_ :: c :: _) => K (.str [c]) s
  | .str _ => y = (.error (indexX "string"), s)
  | r => (plain r = true → y = (.error (notSubX r), s)) ∧ (¬plain r = true → On (w.ask "[]" [r, .int 1] s) y K)
theorem second_iff {r w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Second r w s y K ↔ y = Then (second r w s) k := by
  unfold Second second; split
  · exact h _ _
  · exact Iff.rfl
  · exact Iff.rfl
  · exact h _ _
  · exact Iff.rfl
  · rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- The names of the coroutine functions among the names, behind those of r -/
def asyncsOf (spec : V) : List V → List V → M (List V)
  | [], r => return r
  | a :: l, r => do
    let x ← call "inspect.getattr_static" [spec, a, .none]
    let u ← tryX (call "inspect.unwrap" [x]) ["ValueError"] fun _ => return x
    if (← isA "iscoroutinefunction" [u]) = true then asyncsOf spec l (r ++ [a]) else asyncsOf spec l r
def AsyncsOf (spec : V) (w : World) (y : R V) (K : List V → S → Prop) : List V → List V → S → Prop
  | [], r, s => K r s
  | a :: l, r, s => On (w.ask "inspect.getattr_static" [spec, a, .none] s) y fun x s =>
    let Next := fun u s => IsA "iscoroutinefunction" [u] w s y fun b s => (b = true → AsyncsOf spec w y K l (r ++ [a]) s) ∧ (¬b = true → AsyncsOf spec w y K l r s)
    Or (w.ask "inspect.unwrap" [x] s) ["ValueError"] y (fun _ s => Next x s) Next
theorem asyncsOf_iff {spec w y K} {k : List V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l r s}, AsyncsOf spec w y K l r s ↔ y = Then (asyncsOf spec l r w s) k
  | [], _, _ => h _ _
  | a :: l, r, s => by
    unfold AsyncsOf asyncsOf; simp only [bind_run, ite_run, then_then, then_ite, try_run, then_else, pure_run, then_ok, ask_run]
    have n := fun x (s : S) => isA_iff (f := "iscoroutinefunction") (l := [x]) (w := w) (s := s) (y := y) fun b s => if_iff (c := b = true) (asyncsOf_iff (spec := spec) (w := w) h (l := l) (r := r ++ [a]) (s := s)) (asyncsOf_iff (spec := spec) (w := w) h (l := l) (r := r) (s := s))
    exact on_iff fun _ _ => or_iff (fun _ _ => n _ _) fun _ _ => n _ _
/-- What is put in the __dict__ of the mock -/
def specPut (o cl specSet sig names asyncs : V) : M V := do
  let d ← readP o "__dict__"
  let _ ← into d "_spec_class" cl; let _ ← into d "_spec_set" specSet; let _ ← into d "_spec_signature" sig; let _ ← into d "_mock_methods" names; let _ ← into d "_spec_asyncs" asyncs
  return .none
def SpecPut (o cl specSet sig names asyncs : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__dict__" w s y fun d s =>
  Into d "_spec_class" cl w s y fun s => Into d "_spec_set" specSet w s y fun s => Into d "_spec_signature" sig w s y fun s => Into d "_mock_methods" names w s y fun s => Into d "_spec_asyncs" asyncs w s y fun s => y = (.ok .none, s)
theorem specPut_iff {o a b c d e w s y} : SpecPut o a b c d e w s y ↔ y = specPut o a b c d e w s := by unfold SpecPut specPut; nc
def specX (t : T) : X := builtinX "InvalidSpecError" [] t
/-- The spec is an object, not a list of names; t0 is the moment at which the list _spec_asyncs was made. -/
def specFrom (o spec specSet inst eat : V) (t0 : S) : M V := do
  let c ← (do if (← isA "isinstance" [spec, cls "type"]) = true then return spec else call "type" [spec] : M V)
  let r ← call "_get_signature_object" [spec, inst, eat]
  let sig ← (do if (← truthM r) = true then second r else return r : M V)
  let names ← call "dir" [spec]
  let l ← asyncsOf spec (← iterM names) []
  specPut o c specSet sig names (newV t0 0 (V.list l))
def SpecFrom (o spec specSet inst eat : V) (t0 : S) (w : World) (s : S) (y : R V) : Prop :=
  let Sig := fun c s => On (w.ask "_get_signature_object" [spec, inst, eat] s) y fun r s =>
    let Names := fun sig s => On (w.ask "dir" [spec] s) y fun names s => Iter names w s y fun l s => AsyncsOf spec w y (fun l s => SpecPut o c specSet sig names (newV t0 0 (V.list l)) w s y) l [] s
    Truth r w s y fun b s => (b = true → Second r w s y Names) ∧ (¬b = true → Names r s)
  IsA "isinstance" [spec, .meth (cs "type")] w s y fun b s => (b = true → Sig spec s) ∧ (¬b = true → On (w.ask "type" [spec] s) y Sig)
theorem specFrom_iff {o spec x i e t w s y} : SpecFrom o spec x i e t w s y ↔ y = specFrom o spec x i e t w s := by
  unfold SpecFrom specFrom; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, ask_run, cls]
  have n := fun c sig (s : S) => on_iff (r := w.ask "dir" [spec] s) (y := y) fun names s => iter_iff (v := names) (w := w) (s := s) fun l s => asyncsOf_iff (spec := spec) (w := w) (l := l) (r := []) (s := s) fun l s => specPut_iff (o := o) (a := c) (b := x) (c := sig) (d := names) (e := newV t 0 (V.list l)) (w := w) (s := s) (y := y)
  have g := fun c (s : S) => on_iff (r := w.ask "_get_signature_object" [spec, i, e] s) (y := y) fun r s => truth_iff (v := r) (w := w) (s := s) fun b s => if_iff (c := b = true) (second_iff (r := r) (s := s) (w := w) (n c)) (n c r s)
  exact isA_iff fun _ _ => if_iff (g _ _) (on_iff g)
def addSpecIn (o spec specSet : V) (inst eat : Option V) : M V := do
  if (← isA "_is_instance_mock" [spec]) = true then do raise (specX (cs "Cannot spec a Mock object. [object=" ++ ((← reprM spec) ++ cs "]")))
  else fun w s => (do
    if spec = .none then specPut o .none specSet .none spec (newV s 0 .nil)
    else if (← isA "_is_list" [spec]) = true then specPut o .none specSet .none spec (newV s 0 .nil)
    else specFrom o spec specSet (dflt inst (.bool false)) (dflt eat (.bool false)) s : M V) w s
def AddSpecInAt (o spec specSet : V) (inst eat : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg inst (.bool false) i → ∀ e, Arg eat (.bool false) e →
  IsA "_is_instance_mock" [spec] w s y fun b t => (b = true → Repr spec w t y fun r s => y = (.error (builtinX "InvalidSpecError" [] (cs "Cannot spec a Mock object. [object=" ++ (r ++ cs "]"))), s)) ∧
    (¬b = true → (spec = .none → SpecPut o .none specSet .none spec (newV t 0 .nil) w t y) ∧ (¬spec = .none → IsA "_is_list" [spec] w t y fun b s =>
      (b = true → SpecPut o .none specSet .none spec (newV t 0 .nil) w s y) ∧ (¬b = true → SpecFrom o spec specSet i e t w s y)))
theorem addSpecIn_iff {o a b i e w s y} : AddSpecInAt o a b i e w s y ↔ y = addSpecIn o a b i e w s := by
  unfold AddSpecInAt addSpecIn; repeat rw [one_iff fun _ => arg_iff]
  simp only [bind_run, ite_run]
  exact isA_iff fun _ _ => if_iff (repr_iff fun _ _ => Iff.rfl) (if_iff specPut_iff (isA_iff fun _ _ => if_iff specPut_iff specFrom_iff))
def extendSpec (o more : V) : M V := do
  let m ← meth (← readP o "__dict__") "get" [st "_mock_methods"]
  if (← truthM m) = true then do let _ ← meth m "extend" [more]; let d ← readP o "__dict__"; let _ ← into d "_mock_methods" m; return .none
  else fun w s => (do let l ← iterM more; let d ← readP o "__dict__"; let _ ← into d "_mock_methods" (newV s 0 (V.list l)); return .none : M V) w s
def ExtendSpecAt (o more : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__dict__" w s y fun d s => Meth d "get" [.str (cs "_mock_methods")] w s y fun m s => Truth m w s y fun b t =>
  (b = true → Meth m "extend" [more] w t y fun _ s => ReadP o "__dict__" w s y fun d s => Into d "_mock_methods" m w s y fun s => y = (.ok .none, s)) ∧
  (¬b = true → Iter more w t y fun l s => ReadP o "__dict__" w s y fun d s => Into d "_mock_methods" (newV t 0 (V.list l)) w s y fun s => y = (.ok .none, s))
theorem extendSpec_iff {o a w s y} : ExtendSpecAt o a w s y ↔ y = extendSpec o a w s := by unfold ExtendSpecAt extendSpec; nc

/-! ### reset_mock (:638-667) -/
/-- What stands before the loop: the state of the loop has `visited`; the answer comes at once for a mock that was visited. -/
def resetPre (o : V) (visited retV sideV : Option V) : M ((Ats × V) ⊕ V) := do
  let rest (seen : V) : M ((Ats × V) ⊕ V) := do
    let _ ← setV o "called" (.bool false); let _ ← setV o "call_args" .none; let _ ← setV o "call_count" (.int 0)
    let l ← call "_CallList"; let _ ← setV o "mock_calls" l; let l ← call "_CallList"; let _ ← setV o "call_args_list" l; let l ← call "_CallList"; let _ ← setV o "method_calls" l
    let side : M ((Ats × V) ⊕ V) := do
      let kids : M ((Ats × V) ⊕ V) := do let v ← meth (← readP o "_mock_children") "values"; opens v seen
      if (← truthM (dflt sideV (.bool false))) = true then do let _ ← setV o "_mock_side_effect" .none; kids else kids
    if (← truthM (dflt retV (.bool false))) = true then do let _ ← setV o "_mock_return_value" defaultV; side else side
  if dflt visited .none = .none then fun w s => (do let _ ← call "id" [o]; let i ← call "id" [o]; rest (newV s 0 (V.list [i])) : M ((Ats × V) ⊕ V)) w s
  else do
    let seen := dflt visited .none
    if (← inM (← call "id" [o]) seen) = true then return .inr .none
    else do let f ← readP seen "append"; let i ← call "id" [o]; let _ ← callV f [i]; rest seen
def ResetPre (o : V) (visited retV sideV : Option V) (w : World) (s : S) (y : R ((Ats × V) ⊕ V)) : Prop :=
  ∀ seen, Arg visited .none seen → ∀ r, Arg retV (.bool false) r → ∀ e, Arg sideV (.bool false) e →
  let Rest := fun (seen : V) s => Put o "called" (.bool false) w s y fun s => Put o "call_args" .none w s y fun s => Put o "call_count" (.int 0) w s y fun s =>
    On (w.ask "_CallList" [] s) y fun l s => Put o "mock_calls" l w s y fun s => On (w.ask "_CallList" [] s) y fun l s => Put o "call_args_list" l w s y fun s => On (w.ask "_CallList" [] s) y fun l s => Put o "method_calls" l w s y fun s =>
    let Kids := fun s => ReadP o "_mock_children" w s y fun c s => Meth c "values" [] w s y fun v s => Opens v seen w s y
    let Side := fun s => Truth e w s y fun b s => (b = true → Put o "_mock_side_effect" .none w s y Kids) ∧ (¬b = true → Kids s)
    Truth r w s y fun b s => (b = true → Put o "_mock_return_value" (.meth (cs "DEFAULT")) w s y Side) ∧ (¬b = true → Side s)
  (seen = .none → On (w.ask "id" [o] s) y fun _ t => On (w.ask "id" [o] t) y fun i u => Rest (newV s 0 (V.list [i])) u) ∧
  (¬seen = .none → On (w.ask "id" [o] s) y fun i s => InAt i seen w s y fun b s => (b = true → y = (.ok (.inr .none), s)) ∧
    (¬b = true → ReadP seen "append" w s y fun f s => On (w.ask "id" [o] s) y fun i s => Called f [i] [] w s y fun _ s => Rest seen s))
theorem resetPre_iff {o a b c w s y} : ResetPre o a b c w s y ↔ y = resetPre o a b c w s := by
  unfold ResetPre resetPre; repeat rw [one_iff fun _ => arg_iff]
  simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, ask_run, defaultV, cls]
  have kids := fun seen (s : S) => readP_iff (o := o) (n := "_mock_children") (w := w) (s := s) fun c s => meth_iff (o := c) (n := "values") (a := []) (w := w) (s := s) fun v s => opens_iff (v := v) (t := seen) (w := w) (s := s) (y := y)
  have side := fun seen (s : S) => truth_iff (v := dflt c (.bool false)) (w := w) (s := s) fun b s => if_iff (c := b = true) (put_iff (o := o) (n := "_mock_side_effect") (v := .none) (w := w) (s := s) fun _ s => kids seen s) (kids seen s)
  have rest := fun seen (s : S) => put_iff (o := o) (n := "called") (v := .bool false) (w := w) (s := s) fun _ s => put_iff (o := o) (n := "call_args") (v := .none) (w := w) (s := s) fun _ s => put_iff (o := o) (n := "call_count") (v := .int 0) (w := w) (s := s) fun _ s =>
    on_iff (r := w.ask "_CallList" [] s) fun l s => put_iff (o := o) (n := "mock_calls") (v := l) (w := w) (s := s) fun _ s => on_iff (r := w.ask "_CallList" [] s) fun l s => put_iff (o := o) (n := "call_args_list") (v := l) (w := w) (s := s) fun _ s =>
    on_iff (r := w.ask "_CallList" [] s) fun l s => put_iff (o := o) (n := "method_calls") (v := l) (w := w) (s := s) fun _ s => truth_iff (v := dflt b (.bool false)) (w := w) (s := s) fun b s => if_iff (c := b = true) (put_iff (o := o) (n := "_mock_return_value") (v := .meth (cs "DEFAULT")) (w := w) (s := s) fun _ s => side seen s) (side seen s)
  refine if_iff (on_iff fun _ _ => on_iff fun _ _ => rest _ _) (on_iff fun _ _ => in_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => on_iff fun _ _ => called_iff fun _ _ => rest _ _))
/-- One child: it is asked to reset itself, unless it is a _SpecState or was deleted. -/
def resetKid (retV sideV : V) (seen c : V) : M V := do
  if (← isA "isinstance" [c, cls "_SpecState"]) = true then return seen
  else if c = .meth (cs "_deleted") then return seen
  else do let _ ← methK c "reset_mock" [seen] [(cs "return_value", retV), (cs "side_effect", sideV)]; return seen
def ResetKid (retV sideV : V) (seen c : V) (w : World) (s : S) (y : R ((Ats × V) ⊕ V)) (K : V → S → Prop) : Prop := IsA "isinstance" [c, .meth (cs "_SpecState")] w s y fun b s => (b = true → K seen s) ∧ (¬b = true →
  (c = .meth (cs "_deleted") → K seen s) ∧ (¬c = .meth (cs "_deleted") → MethK c "reset_mock" [seen] [(cs "return_value", retV), (cs "side_effect", sideV)] w s y fun _ s => K seen s))
theorem resetKid_iff {a b t x w s y K} {k : V → S → R ((Ats × V) ⊕ V)} (h : ∀ v s, K v s ↔ y = k v s) : ResetKid a b t x w s y K ↔ y = Then (resetKid a b t x w s) k := by
  unfold ResetKid resetKid; repeat simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, cls]
  exact isA_iff fun _ _ => if_iff (h _ _) (if_iff (h _ _) (methK_iff fun _ _ => h _ _))
def resetFin (o seen : V) : M V := do
  let r ← readP o "_mock_return_value"
  if (← isA "_is_instance_mock" [r]) = true then (if r = o then return .none else do let _ ← meth r "reset_mock" [seen]; return .none) else return .none
def ResetFin (o seen : V) (w : World) (s : S) (y : R ((Ats × V) ⊕ V)) (K : V → S → Prop) : Prop := ReadP o "_mock_return_value" w s y fun r s => IsA "_is_instance_mock" [r] w s y fun b s =>
  (b = true → (r = o → K .none s) ∧ (¬r = o → Meth r "reset_mock" [seen] w s y fun _ s => K .none s)) ∧ (¬b = true → K .none s)
theorem resetFin_iff {o t w s y K} {k : V → S → R ((Ats × V) ⊕ V)} (h : ∀ v s, K v s ↔ y = k v s) : ResetFin o t w s y K ↔ y = Then (resetFin o t w s) k := by
  unfold ResetFin resetFin; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => isA_iff fun _ _ => if_iff (if_iff (h _ _) (meth_iff fun _ _ => h _ _)) (h _ _)
def resetStep (o : V) (visited retV sideV : Option V) : Ats × V → M ((Ats × V) ⊕ V) := turnM (resetPre o visited retV sideV) (resetKid (dflt retV (.bool false)) (dflt sideV (.bool false))) (resetFin o)
def ResetStepAt (o : V) (visited retV sideV : Option V) (w : World) (a : Ats × V) (s : S) (y : R ((Ats × V) ⊕ V)) : Prop := ∀ r, Arg retV (.bool false) r → ∀ e, Arg sideV (.bool false) e → TurnAt (ResetPre o visited retV sideV) (ResetKid r e) (ResetFin o) w a s y
theorem resetStep_iff {o a b c} (w x s y) : ResetStepAt o a b c w x s y ↔ y = resetStep o a b c x w s := by
  unfold ResetStepAt resetStep; repeat rw [one_iff fun _ => arg_iff]
  exact turn_iff (Pre := ResetPre o a b c) (Body := ResetKid (dflt b (.bool false)) (dflt c (.bool false))) (Fin := ResetFin o) (pre := resetPre o a b c) (body := resetKid (dflt b (.bool false)) (dflt c (.bool false))) (fin := resetFin o)
    (fun _ _ _ => resetPre_iff) (fun _ _ _ _ _ _ _ h => resetKid_iff h) (fun _ _ _ _ _ _ h => resetFin_iff h) w x s y

/-! ### configure_mock (:670-689) -/
/-- `setattr(o, t, v)` for a text t -/
def noAttrSetT (o : V) (t : T) : X := builtinX "AttributeError" [] (cs "'" ++ (typeName o ++ (cs "' object has no attribute '" ++ (t ++ cs "' and no __dict__ for setting new attributes"))))
def setN (o : V) (t : T) (v : V) : M V := if plain o = true then raise (noAttrSetT o t) else call "setattr" [o, .str t, v]
def SetN {β : Type} (o : V) (t : T) (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := (plain o = true → y = (.error (noAttrSetT o t), s)) ∧ (¬plain o = true → On (w.ask "setattr" [o, .str t, v] s) y fun _ s => K s)
theorem setN_iff {β : Type} {o t v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : SetN o t v w s y K ↔ y = Then (setN o t v w s) k := by
  unfold SetN setN; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- The object that the names lead to, and the last of them set: the names have one member at least. -/
def putDown (o v : V) : List T → M V | [] => raise badShape | [t] => setN o t v | t :: l => do putDown (← readN o t) v l
def PutDown (v : V) (w : World) (y : R V) (K : S → Prop) : V → List T → S → Prop | _, [], s => y = (.error badShape, s) | o, [t], s => SetN o t v w s y K | o, t :: l, s => ReadN o t w s y fun o s => PutDown v w y K o l s
theorem putDown_iff {v w y K} {k : V → S → R V} (h : ∀ v s, K s ↔ y = k v s) : ∀ {l o s}, PutDown v w y K o l s ↔ y = Then (putDown o v l w s) k
  | [], _, _ => Iff.rfl
  | [t], _, _ => setN_iff h
  | t :: u :: l, _, _ => by unfold PutDown putDown; rw [bind_run, then_then]; exact readN_iff fun _ _ => putDown_iff h
def putAll (o : V) : Names → M V | [] => return .none | p :: l => do let _ ← putDown o p.2 (splitC 46 p.1); putAll o l
def PutAll (o : V) (w : World) (y : R V) : Names → S → Prop | [], s => y = (.ok .none, s) | p :: l, s => ∀ names, Parts 46 p.1 names → PutDown p.2 w y (PutAll o w y l) o names s
theorem putAll_iff {o w y} : ∀ {l s}, PutAll o w y l s ↔ y = putAll o l w s
  | [], _ => Iff.rfl
  | p :: l, _ => by unfold PutAll putAll; rw [one_iff fun _ => parts_iff, bind_run]; exact putDown_iff fun _ _ => putAll_iff
/-- Each name with the number of its dots -/
def byDots (kw : Names) : List (Nat × (T × V)) := kw.map fun p => (p.1.count 46, p)
def configure (o : V) (kw : Names) : M V := putAll o ((CoreLibs.InspectMod.byName (byDots kw)).map (·.2))
def ConfigureAt (o : V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ∀ l, CoreLibs.InspectMod.Stable (kw.map fun p => (p.1.count 46, p)) l → PutAll o w y (l.map (·.2)) s
theorem configure_iff {o kw w s y} : ConfigureAt o kw w s y ↔ y = configure o kw w s := (one_iff fun _ => CoreLibs.InspectMod.stable_iff _ _).trans putAll_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut
