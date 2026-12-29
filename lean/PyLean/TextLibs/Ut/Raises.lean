import PyLean.TextLibs.Ut.Case

/-! Lib/unittest/case.py: _is_subtype, the contexts behind assertRaises, assertWarns and _assertNotWarns, and the methods that make them (:195-380, 807-909, 1424-1457), with their laws. `c` is the name of the class of the context. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `try: v = o.n except AttributeError`: none stands for the exception. -/
def attrO (o : V) (n : String) : M (Option V) := tryO (readP o n) ["AttributeError"]
def AttrOr {β : Type} (o : V) (n : String) (w : World) (s : S) (y : R β) (H : S → Prop) (K : V → S → Prop) : Prop := (plain o = true → H s) ∧ (¬plain o = true → Or (w.ask "getattr" [o, .str (cs n)] s) ["AttributeError"] y (fun _ s => H s) K)
theorem attrOr_iff {β : Type} {o n w s} {y : R β} {H K} {k : Option V → S → R β} (h1 : ∀ s, H s ↔ y = k none s) (h2 : ∀ v s, K v s ↔ y = k (some v) s) : AttrOr o n w s y H K ↔ y = Then (attrO o n w s) k := by
  unfold AttrOr attrO readP; rw [tryO_run]
  by_cases q : plain o = true
  · rw [if_pos q]; exact ⟨fun l => (h1 s).1 (l.1 q), fun l => ⟨fun _ => (h1 s).2 l, fun p => absurd q p⟩⟩
  · rw [if_neg q]; exact ⟨fun l => (or_iff (fun _ s => h1 s) h2).1 (l.2 q), fun l => ⟨fun p => absurd p q, fun _ => (or_iff (fun _ s => h1 s) h2).2 l⟩⟩

/-! ### _is_subtype (:195-198). A tuple is written as its members. -/
def isSubtype (base : V) : V → M V
  | .nil => return .bool true
  | .cons a l => do if (← truthM (← isSubtype base a)) = true then isSubtype base l else return .bool false
  | v => do
    let r ← call "isinstance" [v, cls "type"]
    if (← truthM r) = true then call "issubclass" [v, base] else return r
/-- A class below base, or a tuple whose members are that; the first member that is not ends it. K gets the answer. -/
def IsSubtype {β : Type} (base : V) (w : World) (y : R β) : V → S → (V → S → Prop) → Prop
  | .nil, s, K => K (.bool true) s
  | .cons a l, s, K => IsSubtype base w y a s fun r s => Truth r w s y fun b s => (b = true → IsSubtype base w y l s K) ∧ (¬b = true → K (.bool false) s)
  | v, s, K => On (w.ask "isinstance" [v, .meth (cs "type")] s) y fun r s => Truth r w s y fun b s => (b = true → On (w.ask "issubclass" [v, base] s) y K) ∧ (¬b = true → K r s)
theorem isSubtype_iff {β : Type} {base w} {y : R β} : ∀ v s {K} {k : V → S → R β}, (∀ v s, K v s ↔ y = k v s) → (IsSubtype base w y v s K ↔ y = Then (isSubtype base v w s) k)
  | .nil, _, _, _, h => h _ _
  | .cons a l, s, _, _, h => by
    unfold IsSubtype isSubtype; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
    exact isSubtype_iff a s fun _ _ => truth_iff fun _ _ => if_iff (isSubtype_iff l _ h) (h _ _)
  | .none, _, _, _, h | .bool _, _, _, _, h | .int _, _, _, _, h | .str _, _, _, _, h | .obj _, _, _, _, h | .meth _, _, _, _, h | .dict _, _, _, _, h => by
    unfold IsSubtype isSubtype; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, ask_run, cls]
    exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff h) (h _ _)
def IsSubtypeAt (base v : V) (w : World) (s : S) (y : R V) : Prop := IsSubtype base w y v s fun r s => y = (.ok r, s)
theorem isSubtypeAt_iff {b v w s y} : IsSubtypeAt b v w s y ↔ y = isSubtype b v w s := by
  have := isSubtype_iff (base := b) (w := w) (y := y) v s (K := fun r s => y = (.ok r, s)) (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl
  rwa [then_pure] at this

/-! ### _BaseTestCaseContext (:200-207) and the making of the others (:209-219) -/
def ctxInit (tc : V) : M V := do set "self.test_case" tc; return .none
def raiseFailure (c : T) (standard : V) : M V := do
  let f ← readP (← sf c "test_case") "_formatMessage"
  let m ← callV f [← sf c "msg", standard]
  let e ← readP (← sf c "test_case") "failureException"
  raiseV (← callV e [m])
def RaiseFailureAt (c : T) (standard : V) (w : World) (s : S) (y : R V) : Prop := Self s c "test_case" y fun t => ReadP t "_formatMessage" w s y fun f s => Self s c "msg" y fun m => Called f [m, standard] [] w s y fun m s =>
  Self s c "test_case" y fun t => ReadP t "failureException" w s y fun e s => Called e [m] [] w s y fun e s => Raised e s y
theorem raiseFailure_iff {c m w s y} : RaiseFailureAt c m w s y ↔ y = raiseFailure c m w s := by unfold raiseFailure RaiseFailureAt; utc
def raisesInit (expected tc regex : V) : M V := do
  let _ ← ctxInit tc
  puts [(cs "self.expected", expected), (cs "self.test_case", tc)]
  let r ← (if regex = .none then return regex else call "re.compile" [regex] : M V)
  puts [(cs "self.expected_regex", r), (cs "self.obj_name", .none), (cs "self.msg", .none)]
  return .none
def raisesInitA (expected tc : V) (regex : Option V) : M V := raisesInit expected tc (dflt regex .none)
def RaisesInitAt (expected tc regex : V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest (r : V) (s : S) : Prop := y = (.ok .none, s.put [(cs "self.expected_regex", r), (cs "self.obj_name", .none), (cs "self.msg", .none)])
  let s := s.put [(cs "self.test_case", tc), (cs "self.expected", expected), (cs "self.test_case", tc)]
  (regex = .none → Rest .none s) ∧ (¬regex = .none → On (w.ask "re.compile" [regex] s) y Rest)
theorem raisesInit_iff {a b r w s y} : RaisesInitAt a b r w s y ↔ y = raisesInit a b r w s := by
  unfold raisesInit RaisesInitAt ctxInit; simp only [bind_run, set_run, puts, then_ok, pure_run, ite_run, then_ite, ask_run, put_put]
  exact if_iff2 (fun h => by rw [h]; exact Iff.rfl) fun _ => on_iff fun _ _ => Iff.rfl

/-! ### handle (:221-248) -/
def excArgs (e : X) : List V := [.meth (e.mro.headD []), excObj e, .meth (cs "traceback")]
/-- `with self: m` -/
def withSelf (m : M V) : M V := do
  let _ ← call "self.__enter__"
  fun w s => match m w s with
    | (.error e, s) => (do if (← truthM (← call "self.__exit__" (excArgs e))) = true then return .none else raise e : M V) w s
    | (.ok _, s) => (do let _ ← call "self.__exit__" [.none, .none, .none]; return .none : M V) w s
/-- What a with statement around a block with the outcome x gives: a true answer of `__exit__` ends the exception, its own exception comes out. -/
def WithSelf (x : R V) (w : World) (y : R V) : Prop := (∀ e s, x = (.error e, s) → On (w.ask "self.__exit__" [.meth (e.mro.headD []), excObj e, .meth (cs "traceback")] s) y fun r s => Truth r w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error e, s))) ∧
  ∀ v s, x = (.ok v, s) → On (w.ask "self.__exit__" [.none, .none, .none] s) y fun _ s => y = (.ok .none, s)
theorem withSelf_iff {m : M V} {w s} {y : R V} : On (w.ask "self.__enter__" [] s) y (fun _ s => WithSelf (m w s) w y) ↔ y = withSelf m w s := by
  unfold withSelf; rw [bind_run]; refine on_iff fun _ s => ?_
  unfold WithSelf excArgs; rcases m w s with ⟨e | v, s⟩
  · have : (On (w.ask "self.__exit__" [.meth (e.mro.headD []), excObj e, .meth (cs "traceback")] s) y fun r s => Truth r w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error e, s))) ↔ _ := on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl
    simp only [bind_run, ite_run, then_then, pure_run, raise_run]
    exact ⟨fun l => this.1 (l.1 e s rfl), fun l => ⟨fun _ _ q => (by cases q; exact this.2 l), fun _ _ q => by cases q⟩⟩
  · exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l.2 v s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (on_iff fun _ _ => Iff.rfl).2 l⟩⟩
/-- `kwargs.pop("msg", None)` -/
def popMsg (kw : Names) : V × Names := ((kw.lookup (cs "msg")).getD .none, kw.filter fun x => x.1 ≠ cs "msg")
def handle (c : T) (name : T) (args : List V) (kw : Names) : M V := do
  let e ← sf c "expected"
  let b ← sf c "_base_type"
  if (← truthM (← isSubtype b e)) = false then do raise (typeX (name ++ (cs "() arg 1 must be " ++ (← strM (← sf c "_base_type_str")))))
  else match args with
    | [] => do
      set "self.msg" (popMsg kw).1
      match (popMsg kw).2 with
        | (k, _) :: _ => raise (typeX (UnicodeObj.unicodeRepr k ++ cs " is an invalid keyword argument for this function"))
        | [] => return me
    | f :: args => do
      let n ← (do match ← attrO f "__name__" with | some n => return n | none => return .str (← strM f) : M V)
      set "self.obj_name" n
      withSelf (callV f args kw)
/-- v is the message of kw, None without one, and l what else is in kw. -/
def Popped (kw : Names) (v : V) (l : Names) : Prop := (kw.lookup (cs "msg") = some v ∨ (kw.lookup (cs "msg") = none ∧ v = .none)) ∧ l = kw.filter fun x => x.1 ≠ cs "msg"
theorem popped_iff {kw v l} : Popped kw v l ↔ (v, l) = popMsg kw := by
  unfold Popped popMsg; cases kw.lookup (cs "msg") with
  | none => simp only [reduceCtorEq, true_and, false_or, Option.getD_none, Prod.mk.injEq]
  | some a => simp only [Option.some.injEq, reduceCtorEq, false_and, or_false, Option.getD_some, Prod.mk.injEq, eq_comm]
/-- What an object is called: its `__name__`, whatever that is, or its text when it has none -/
def NameOf (o : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := AttrOr o "__name__" w s y (fun s => Str o w s y fun t s => K (.str t) s) K
def HandleCtxAt (c : T) (name : T) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := Self s c "expected" y fun e => Self s c "_base_type" y fun b => IsSubtype b w y e s fun r s => Truth r w s y fun b s =>
  (b = false → Self s c "_base_type_str" y fun t => Str t w s y fun t s => y = (.error (typeX (name ++ (cs "() arg 1 must be " ++ t))), s)) ∧ (¬b = false →
    (args = [] → ∀ v l, Popped kw v l → (l = [] → y = (.ok (.meth (cs "self")), s.put [(cs "self.msg", v)])) ∧
      ∀ k x r, l = (k, x) :: r → y = (.error (typeX (UnicodeObj.unicodeRepr k ++ cs " is an invalid keyword argument for this function")), s.put [(cs "self.msg", v)])) ∧
    ∀ f l, args = f :: l → NameOf f w s y fun n s => On (w.ask "self.__enter__" [] (s.put [(cs "self.obj_name", n)])) y fun _ s => ∀ x, (Called f l kw w s x fun r s => x = (.ok r, s)) → WithSelf x w y)
theorem handleCtx_iff {c n a k w s y} : HandleCtxAt c n a k w s y ↔ y = handle c n a k w s := by
  unfold handle HandleCtxAt; simp only [bind_run, ite_run]
  refine self_iff fun e => self_iff fun b => ?_
  refine isSubtype_iff e s fun _ _ => truth_iff fun _ s => if_iff ?_ ?_
  · simp only [bind_run, then_then, raise_run]; exact self_iff fun _ => str_iff fun _ _ => Iff.rfl
  · cases a with
    | nil =>
      simp only [bind_run, set_run, then_ok]
      refine Iff.trans (b := (popMsg k).2 = [] ∧ y = (.ok me, s.put [(cs "self.msg", (popMsg k).1)]) ∨ ∃ q x r, (popMsg k).2 = (q, x) :: r ∧ y = (.error (typeX (UnicodeObj.unicodeRepr q ++ cs " is an invalid keyword argument for this function")), s.put [(cs "self.msg", (popMsg k).1)])) ?_ ?_
      · constructor
        · intro l
          have := l.1 trivial (popMsg k).1 (popMsg k).2 (popped_iff.2 rfl)
          cases h : (popMsg k).2 with
          | nil => exact .inl ⟨rfl, this.1 h⟩
          | cons p r => obtain ⟨q, x⟩ := p; exact .inr ⟨q, x, r, rfl, this.2 q x r h⟩
        · refine fun l => ⟨fun _ v m h => ?_, fun _ _ q => by cases q⟩
          have h := popped_iff.1 h; have h1 : v = (popMsg k).1 := by rw [← h]
          have h2 : m = (popMsg k).2 := by rw [← h]
          subst h1 h2
          rcases l with ⟨a, b⟩ | ⟨q, x, r, a, b⟩
          · exact ⟨fun _ => b, fun _ _ _ p => by rw [a] at p; cases p⟩
          · exact ⟨fun p => (by rw [a] at p; cases p), fun _ _ _ p => by rw [a] at p; cases p; exact b⟩
      · cases (popMsg k).2 with
        | nil => exact ⟨fun l => l.elim (·.2) fun ⟨_, _, _, q, _⟩ => (by cases q), fun l => .inl ⟨rfl, l⟩⟩
        | cons p r => obtain ⟨q, x⟩ := p; exact ⟨fun l => l.elim (fun q => by cases q.1) fun ⟨_, _, _, q, h⟩ => (by cases q; exact h), fun l => .inr ⟨_, _, _, rfl, l⟩⟩
    | cons f l =>
      have : (NameOf f w s y fun n s => On (w.ask "self.__enter__" [] (s.put [(cs "self.obj_name", n)])) y fun _ s => ∀ x, (Called f l k w s x fun r s => x = (.ok r, s)) → WithSelf x w y) ↔
          y = (do
            let n ← (do match ← attrO f "__name__" with | some n => return n | none => return .str (← strM f) : M V)
            set "self.obj_name" n
            withSelf (callV f l k) : M V) w s := by
        unfold NameOf; simp only [bind_run, then_then, set_run, then_ok]
        have go : ∀ (n : V) (s : S), (On (w.ask "self.__enter__" [] (s.put [(cs "self.obj_name", n)])) y fun _ s => ∀ x, (Called f l k w s x fun r s => x = (.ok r, s)) → WithSelf x w y) ↔ y = withSelf (callV f l k) w (s.put [(cs "self.obj_name", n)]) := fun n s =>
          (handleCtx_iff.on_iff_congr (L := fun _ s => WithSelf (callV f l k w s) w y) fun _ _ => one_iff (Q := fun x => WithSelf x w y) fun x => called_run (y := x)).trans withSelf_iff
        refine attrOr_iff (fun s => ?_) fun v s => ?_
        · simp only [bind_run, then_then, pure_run, then_ok]; exact str_iff fun _ _ => go _ _
        · exact go _ _
      exact ⟨fun q => this.1 (q.2 f l rfl), fun q => ⟨fun p => (by cases p), fun _ _ p => by cases p; exact this.2 q⟩⟩
where on_iff_congr {α β : Type} {r : R α} {y : R β} {K L : α → S → Prop} (h : ∀ a s, K a s ↔ L a s) : On r y K ↔ On r y L := ⟨fun l => ⟨l.1, fun a s q => (h a s).1 (l.2 a s q)⟩, fun l => ⟨l.1, fun a s q => (h a s).2 (l.2 a s q)⟩⟩

/-! ### _AssertRaisesContext.__exit__ (:260-285) -/
def enterSelf : M V := return me
/-- `self.expected.__name__`, or `str(self.expected)` -/
def expectedName (c : T) : M V := do match ← attrO (← sf c "expected") "__name__" with | some n => return n | none => return .str (← strM (← sf c "expected"))
/-- `self._raiseFailure('"{}" does not match "{}"'.format(rx.pattern, str(v)))` -/
def noMatch (rx v : V) : M V := do
  let p ← readP rx "pattern"
  let t ← strM v
  call "self._raiseFailure" [.str (cs "\"" ++ ((← shown p) ++ (cs "\" does not match \"" ++ (t ++ cs "\""))))]
/-- `self._raiseFailure("{} <word> by {}".format(name, self.obj_name))` if the object has a name, or without it -/
def notDone (c : T) (word : String) (name : V) : M V := do
  if (← truthM (← sf c "obj_name")) = true then do
    let o ← sf c "obj_name"
    let n ← shown name
    let o ← shown o
    call "self._raiseFailure" [.str (n ++ (cs (" " ++ word ++ " by ") ++ o))]
  else do call "self._raiseFailure" [.str ((← shown name) ++ cs (" " ++ word))]
/-- What comes behind the if statement (:273-285) -/
def raisesRest (c : T) (type value : V) : M V := do
  if (← truthM (← call "issubclass" [type, ← sf c "expected"])) = false then return .bool false
  else do
    set "self.exception" (← callV (← readP value "with_traceback") [.none])
    let rx ← sf c "expected_regex"
    if rx = .none then return .bool true
    else do
      let f ← readP rx "search"
      let t ← strM value
      if (← truthM (← callV f [.str t])) = false then do let _ ← noMatch rx value; return .bool true else return .bool true
def raisesExit (c : T) (type value tb : V) : M V := do
  let _ ← (if type = .none then do notDone c "not raised" (← expectedName c) else call "traceback.clear_frames" [tb] : M V)
  raisesRest c type value
def ExpectedName (c : T) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := Self s c "expected" y fun e => AttrOr e "__name__" w s y (fun s => Self s c "expected" y fun e => Str e w s y fun t s => K (.str t) s) K
theorem expectedName_iff {c w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ExpectedName c w s y K ↔ y = Then (expectedName c w s) k := by
  unfold ExpectedName expectedName; simp only [bind_run, then_then]
  refine self_iff fun _ => attrOr_iff (fun s => ?_) fun _ _ => h _ _
  simp only [bind_run, then_then, pure_run, then_ok]; exact self_iff fun _ => str_iff fun _ _ => h _ _
def NoMatch (rx v : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ReadP rx "pattern" w s y fun p s => Str v w s y fun t s => Shown p w s y fun p s => On (w.ask "self._raiseFailure" [.str (cs "\"" ++ (p ++ (cs "\" does not match \"" ++ (t ++ cs "\""))))] s) y K
theorem noMatch_iff {r v w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : NoMatch r v w s y K ↔ y = Then (noMatch r v w s) k := by
  unfold NoMatch noMatch; simp only [bind_run, then_then, ask_run]; exact readP_iff fun _ _ => str_iff fun _ _ => shown_iff fun _ _ => on_iff h
def NotDone (c : T) (by_ alone : String) (name : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := Self s c "obj_name" y fun o => Truth o w s y fun b s =>
  (b = true → Self s c "obj_name" y fun o => Shown name w s y fun n s => Shown o w s y fun o s => On (w.ask "self._raiseFailure" [.str (n ++ (cs by_ ++ o))] s) y K) ∧
  (¬b = true → Shown name w s y fun n s => On (w.ask "self._raiseFailure" [.str (n ++ cs alone)] s) y K)
theorem notDone_iff {c n name w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : NotDone c (" " ++ n ++ " by ") (" " ++ n) name w s y K ↔ y = Then (notDone c n name w s) k := by
  unfold NotDone notDone; simp only [bind_run, then_then, ask_run, ite_run, then_ite]
  exact self_iff fun _ => truth_iff fun _ _ => if_iff (self_iff fun _ => shown_iff fun _ _ => shown_iff fun _ _ => on_iff h) (shown_iff fun _ _ => on_iff h)
def RaisesRest (c : T) (type value : V) (w : World) (s : S) (y : R V) : Prop := Self s c "expected" y fun e => On (w.ask "issubclass" [type, e] s) y fun b s => Truth b w s y fun b s => (b = false → y = (.ok (.bool false), s)) ∧ (¬b = false →
  ReadP value "with_traceback" w s y fun f s => Called f [.none] [] w s y fun x s => Self (s.put [(cs "self.exception", x)]) c "expected_regex" y fun rx => (rx = .none → y = (.ok (.bool true), s.put [(cs "self.exception", x)])) ∧ (¬rx = .none →
    ReadP rx "search" w (s.put [(cs "self.exception", x)]) y fun f s => Str value w s y fun t s => Called f [.str t] [] w s y fun m s => Truth m w s y fun m s => (m = false → NoMatch rx value w s y fun _ s => y = (.ok (.bool true), s)) ∧ (¬m = false → y = (.ok (.bool true), s))))
theorem raisesRest_iff {c a b w s y} : RaisesRest c a b w s y ↔ y = raisesRest c a b w s := by
  unfold raisesRest RaisesRest; simp only [bind_run, ite_run, then_then, pure_run, ask_run, set_run, then_ok]
  refine self_iff fun _ => on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => called_iff fun _ _ => ?_)
  refine self_iff fun _ => if_iff Iff.rfl (readP_iff fun _ _ => str_iff fun _ _ => called_iff fun _ _ => truth_iff fun _ _ => if_iff (noMatch_iff fun _ _ => Iff.rfl) Iff.rfl)
/-- Should _raiseFailure of a subclass give an answer, the rest of the body runs. -/
def RaisesExitAt (c : T) (type value tb : V) (w : World) (s : S) (y : R V) : Prop :=
  (type = .none → ExpectedName c w s y fun n s => NotDone c " not raised by " " not raised" n w s y fun _ s => RaisesRest c type value w s y) ∧ (¬type = .none → On (w.ask "traceback.clear_frames" [tb] s) y fun _ s => RaisesRest c type value w s y)
theorem raisesExit_iff {c a b d w s y} : RaisesExitAt c a b d w s y ↔ y = raisesExit c a b d w s := by
  unfold raisesExit RaisesExitAt; simp only [bind_run, ite_run, then_then, then_ite, ask_run]
  exact if_iff (expectedName_iff fun _ _ => notDone_iff (n := "not raised") fun _ _ => raisesRest_iff) (on_iff fun _ _ => raisesRest_iff)

/-! ### The methods that make a context (:807-909, 1424-1457) -/
def through (ctx : String) (init : List V) (name : String) (args : List V) (kw : Names) : M V := do callV (← readP (← call ctx init) "handle") [st name, V.list args, dictV kw]
def assertRaisesU (e : V) := through "_AssertRaisesContext" [e, me] "assertRaises"
def assertWarnsU (e : V) := through "_AssertWarnsContext" [e, me] "assertWarns"
def assertNotWarnsU (e : V) := through "_AssertNotWarnsContext" [e, me] "_assertNotWarns"
def assertRaisesRegexU (e rx : V) := through "_AssertRaisesContext" [e, me, rx] "assertRaisesRegex"
def assertWarnsRegexU (e rx : V) := through "_AssertWarnsContext" [e, me, rx] "assertWarnsRegex"
def ThroughAt (ctx : String) (init : List V) (name : String) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask ctx init s) y fun x s => ReadP x "handle" w s y fun f s => Called f [.str (cs name), V.list args, dictV kw] [] w s y fun r s => y = (.ok r, s)
theorem through_iff {c i n a k w s y} : ThroughAt c i n a k w s y ↔ y = through c i n a k w s := by unfold through ThroughAt; simp only [bind_run, then_then, ask_run]; exact on_iff fun _ _ => readP_iff fun _ _ => called_run
def assertLogsU (logger level formatter : Option V) : M V := call "_AssertLogsContext" [me, dflt logger .none, dflt level .none] [(cs "no_logs", .bool false), (cs "formatter", dflt formatter .none)]
def assertNoLogsU (logger level : Option V) : M V := call "_AssertLogsContext" [me, dflt logger .none, dflt level .none] [(cs "no_logs", .bool true)]
end PyLean.TextLibs.Pdb.Out.Dt.Ut
