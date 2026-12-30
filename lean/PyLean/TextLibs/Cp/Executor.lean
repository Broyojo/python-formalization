import PyLean.TextLibs.Cp.Manager

/-! Lib/concurrent/futures/process.py, CPython 3.15.2: the limits of the system, the iterator behind map() and ProcessPoolExecutor (:684-1060), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _check_system_limits (:688-717) -/
def lacksT : String := "This Python build lacks multiprocessing.synchronize, usually due to named semaphores being unavailable on this platform."
def noImplX (t : T) : X := builtinX "NotImplementedError" ["RuntimeError"] t
/-- `raise NotImplementedError(v)` for a text v -/
def raiseText (v : V) : L V := match v with | .str t => fail (noImplX t) | _ => fail badShape
def RaiseText (v : V) (s : S) (y : R V) : Prop := (∀ t, v = .str t → y = (.error (builtinX "NotImplementedError" ["RuntimeError"] t), s)) ∧ ((∀ t, v ≠ .str t) → y = (.error badShape, s))
theorem raiseText_iff {v} {w : World} {s y} : RaiseText v s y ↔ Gives (raiseText v) w s y := by
  unfold RaiseText raiseText; cases v with
  | str t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => absurd rfl (n t)⟩⟩ gives_raise
  | _ => exact Iff.trans ⟨fun g => g.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ gives_raise
/-- Too few: n is what sysconf gave, an int. -/
def fewSems (n : V) : L V := match numOf n with | some i => do let t := cs "system provides too few semaphores (" ++ (Bd.num i ++ cs " available, 256 necessary)"); let _ ← lift (setP "_system_limited" (.str t)); fail (noImplX t) | none => fail badShape
def FewSems (n : V) (s : S) (y : R V) : Prop := (∀ i, numOf n = some i → PutP "_system_limited" (.str (cs "system provides too few semaphores (" ++ (Bd.num i ++ cs " available, 256 necessary)"))) s fun s =>
  y = (.error (builtinX "NotImplementedError" ["RuntimeError"] (cs "system provides too few semaphores (" ++ (Bd.num i ++ cs " available, 256 necessary)"))), s)) ∧ (numOf n = none → y = (.error badShape, s))
theorem fewSems_iff {n} {w : World} {s y} : FewSems n s y ↔ Gives (fewSems n) w s y := by
  unfold FewSems fewSems; rw [opt_two]; cases numOf n with | none => exact gives_raise | some i => dsimp only; exact step_iff (fun _ h => putP_iff h) fun _ _ => gives_raise
def limitsRest : L V := do
  let _ ← lift (setP "_system_limits_checked" (.bool true))
  match ← tryL (do let v ← fn "import" [.str (cs "multiprocessing.synchronize")]; return v) ["ImportError"] with
  | .inl _ => do let _ ← lift (setP "_system_limited" (.str (cs lacksT))); fail (noImplX (cs lacksT))
  | .inr _ => do
    match ← tryL (do let v ← fn "os.sysconf" [.str (cs "SC_SEM_NSEMS_MAX")]; return v) ["AttributeError", "ValueError"] with
    | .inl _ => return .none
    | .inr n => do if (← is (← lift (eqM n (.int (-1))))) = true then return .none else do if (← lift (leastI n 256)) = true then return .none else fewSems n
def LimitsRest (w : World) (s : S) (y : R V) : Prop := PutP "_system_limits_checked" (.bool true) s fun s =>
  Caught (fun r : R V => On (w.ask "import" [.str (cs "multiprocessing.synchronize")] s) r fun v s => r = (.ok v, s)) ["ImportError"] y (fun _ s => PutP "_system_limited" (.str (cs lacksT)) s fun s => y = (.error (builtinX "NotImplementedError" ["RuntimeError"] (cs lacksT)), s)) fun _ s =>
  Caught (fun r : R V => On (w.ask "os.sysconf" [.str (cs "SC_SEM_NSEMS_MAX")] s) r fun v s => r = (.ok v, s)) ["AttributeError", "ValueError"] y (fun _ s => y = (.ok .none, s)) fun n s =>
    Compared n (.int (-1)) w s y fun e s => Truth e w s y fun e s => (e = true → y = (.ok .none, s)) ∧ (¬e = true → LeastI n 256 w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → FewSems n s y))
theorem limitsRest_iff {w s y} : LimitsRest w s y ↔ Gives limitsRest w s y := by unfold LimitsRest limitsRest noImplX; cp; exact fewSems_iff
def checkLimits (_ : Unit) : L V := do
  if (← is (← lift (gP "_system_limits_checked"))) = true then do
    if (← is (← lift (gP "_system_limited"))) = true then raiseText (← lift (gP "_system_limited")) else limitsRest
  else limitsRest
def CheckLimitsAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := GPAt "_system_limits_checked" s y fun c s => Truth c w s y fun c s =>
  (c = true → GPAt "_system_limited" s y fun l s => Truth l w s y fun b s => (b = true → GPAt "_system_limited" s y fun l s => RaiseText l s y) ∧ (¬b = true → LimitsRest w s y)) ∧ (¬c = true → LimitsRest w s y)
theorem checkLimits_iff {a w s y} : CheckLimitsAt a w s y ↔ Gives (checkLimits a) w s y := by unfold CheckLimitsAt checkLimits; cp <;> first | exact raiseText_iff | exact limitsRest_iff

/-! ### _chain_from_iterable_of_lists (:720-729): a generator, by what its __next__() does -/
/-- A list with these members, in the order in which they are to come, or an object that is asked -/
abbrev Elem := List V ⊕ V
/-- Where the generator is: not begun with the iterable v, at a yield, or at the end -/
inductive Place | start (v : V) | at (q : Src) (e : Option Elem) | over
/-- The generator and the lists that it has fetched so far, each with what is in it now: the body changes them in place. -/
structure Gen where
  place : Place
  lists : List (List V) := []
/-- What next(g) does: it gives a member, raises StopIteration as the end, or raises e. -/
inductive Out | gave (v : V) | ended | raised (e : X)
/-- What is at hand: the iterator, the element and the lists -/
abbrev At3 := Src × Option Elem × List (List V)
/-- A StopIteration from inside is a RuntimeError. -/
def outX (e : X) : X := if e.is "StopIteration" = true then stoppedX else e
/-- `element.reverse()`: a list is turned round, so that pop() gives its members from the first on. -/
def turnRound (x : V) : L Elem := match kdOf x with
  | .lst l => return .inl l
  | _ => if isObj x = true then do let _ ← me x "reverse"; return .inr x else if kindName x = cs "bytearray" then fail badShape else fail (builtinX "AttributeError" [] (cs "'" ++ (kindName x ++ cs "' object has no attribute 'reverse'")))
def TurnRound (x : V) (w : World) (s : S) (y : R Elem) : Prop := (∀ l, kdOf x = .lst l → y = (.ok (.inl l), s)) ∧ ((¬∃ l, kdOf x = .lst l) → (isObj x = true → MethK x "reverse" [] [] w s y fun _ s => y = (.ok (.inr x), s)) ∧
  (¬isObj x = true → (kindName x = cs "bytearray" → y = (.error badShape, s)) ∧ (¬kindName x = cs "bytearray" → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName x ++ cs "' object has no attribute 'reverse'"))), s))))
/-- What is in a list right after reverse() -/
def turned : Elem → List (List V) | .inl l => [l.reverse] | .inr _ => []
def chainTurn (p : At3) : L (At3 ⊕ (Out × Gen)) := match p.2.1 with
  | none => do match ← tryL (do match ← lift (nextM p.1) with | none => return none | some (x, q) => do let e ← turnRound x; return some (q, e)) ["BaseException"] with
    | .inl e => return .inr (.raised (outX e), ⟨.over, p.2.2⟩)
    | .inr none => return .inr (.ended, ⟨.over, p.2.2⟩)
    | .inr (some (q, e)) => return .inl (q, some e, p.2.2 ++ turned e)
  | some (.inl []) => return .inl (p.1, none, p.2.2)
  | some (.inl (v :: l)) => return .inr (.gave v, ⟨.at p.1 (some (.inl l)), p.2.2.dropLast ++ [l.reverse]⟩)
  | some (.inr x) => do match ← tryL (do if (← is x) = true then do let v ← me x "pop"; return some v else return none) ["BaseException"] with
    | .inl e => return .inr (.raised (outX e), ⟨.over, p.2.2⟩)
    | .inr none => return .inl (p.1, none, p.2.2)
    | .inr (some v) => return .inr (.gave v, ⟨.at p.1 (some (.inr x)), p.2.2⟩)
/-- An exception e that leaves the body: the generator is at its end, and the lists stay as they are. -/
def Leaves {α : Type} (e : X) (l : List (List V)) (s : S) (y : R (α ⊕ (Out × Gen))) : Prop :=
  (e.is "StopIteration" = true → y = (.ok (.inr (.raised (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), ⟨.over, l⟩)), s)) ∧ (¬e.is "StopIteration" = true → y = (.ok (.inr (.raised e, ⟨.over, l⟩)), s))
/-- One turn: with no element at hand the next one is fetched and turned round; else its last member is taken out and yielded, or it is empty. -/
def ChainTurn (w : World) (p : At3) (s : S) (y : R (At3 ⊕ (Out × Gen))) : Prop :=
  (p.2.1 = none → Caught (fun z : R (Option (Src × Elem)) => Member p.1 w s z (fun s => z = (.ok none, s)) fun x q s => Behind (TurnRound x w s) z fun e s => z = (.ok (some (q, e)), s)) ["BaseException"] y (fun e s => Leaves e p.2.2 s y) fun r s =>
    (r = none → y = (.ok (.inr (.ended, ⟨.over, p.2.2⟩)), s)) ∧ (∀ q l, r = some (q, .inl l) → y = (.ok (.inl (q, some (.inl l), p.2.2 ++ [l.reverse])), s)) ∧ ∀ q x, r = some (q, .inr x) → y = (.ok (.inl (q, some (.inr x), p.2.2)), s)) ∧
  (p.2.1 = some (.inl []) → y = (.ok (.inl (p.1, none, p.2.2)), s)) ∧ (∀ v l, p.2.1 = some (.inl (v :: l)) → y = (.ok (.inr (.gave v, ⟨.at p.1 (some (.inl l)), p.2.2.dropLast ++ [l.reverse]⟩)), s)) ∧
  ∀ x, p.2.1 = some (.inr x) → Caught (fun z : R (Option V) => Truth x w s z fun b s => (b = true → MethK x "pop" [] [] w s z fun v s => z = (.ok (some v), s)) ∧ (¬b = true → z = (.ok none, s))) ["BaseException"] y (fun e s => Leaves e p.2.2 s y) fun r s =>
    (r = none → y = (.ok (.inl (p.1, none, p.2.2)), s)) ∧ ∀ v, r = some v → y = (.ok (.inr (.gave v, ⟨.at p.1 (some (.inr x)), p.2.2⟩)), s)
theorem turnRound_iff {x w s y} : TurnRound x w s y ↔ Gives (turnRound x) w s y := by
  unfold TurnRound turnRound; cases kdOf x with
  | lst l => exact Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => absurd ⟨l, rfl⟩ n⟩⟩ gives_pure
  | _ => refine Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ ?_; cp <;> exact gives_raise
theorem leaves_iff {α : Type} {e l} {w : World} {s} {y : R (α ⊕ (Out × Gen))} : Leaves e l s y ↔ Gives (return .inr (.raised (outX e), ⟨.over, l⟩) : L (α ⊕ (Out × Gen))) w s y := by
  refine Iff.trans ?_ gives_pure; unfold Leaves outX stoppedX; by_cases q : e.is "StopIteration" = true
  · rw [if_pos q]; exact ⟨fun g => g.1 q, fun g => ⟨fun _ => g, fun n => absurd q n⟩⟩
  · rw [if_neg q]; exact ⟨fun g => g.2 q, fun g => ⟨fun n => absurd n q, fun _ => g⟩⟩
theorem chainTurn_iff {w} (p s y) : ChainTurn w p s y ↔ Gives (chainTurn p) w s y := by
  unfold ChainTurn chainTurn; obtain ⟨q, e, h⟩ := p; rcases e with _ | (_ | ⟨v, l⟩) | x
  · refine Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun e => (by cases e), fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩ ?_
    refine caught_iff (fun z => ?_) (fun _ _ => leaves_iff) fun r s => ?_
    · exact step_iff (K := fun o s => match o with | none => z = (.ok none, s) | some (x, q) => Behind (TurnRound x w s) z fun e s => z = (.ok (some (q, e)), s)) (fun _ h => member_iff (fun s => h none s) fun x q s => h (some (x, q)) s) fun o s => by
        rcases o with _ | ⟨x, q⟩
        · exact gives_pure
        · exact behind_iff (fun _ => turnRound_iff) fun _ _ => gives_pure
    · rcases r with _ | ⟨q, l | x⟩
      · exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ _ e => (by cases e), fun _ _ e => by cases e⟩⟩ gives_pure
      · exact Iff.trans ⟨fun g => g.2.1 _ _ rfl, fun g => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact g), fun _ _ e => by cases e⟩⟩ gives_pure
      · exact Iff.trans ⟨fun g => g.2.2 _ _ rfl, fun g => ⟨fun e => (by cases e), fun _ _ e => (by cases e), fun _ _ e => by cases e; exact g⟩⟩ (by simpa only [turned, List.append_nil] using gives_pure)
  · exact Iff.trans ⟨fun g => g.2.1 rfl, fun g => ⟨fun e => (by cases e), fun _ => g, fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩ gives_pure
  · exact Iff.trans ⟨fun g => g.2.2.1 _ _ rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ gives_pure
  · refine Iff.trans ⟨fun g => g.2.2.2 _ rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ _ e => (by cases e), fun _ e => by cases e; exact g⟩⟩ ?_
    refine caught_iff (fun z => by cp) (fun _ _ => leaves_iff) fun r s => ?_
    rcases r with _ | v
    · exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => by cases e⟩⟩ gives_pure
    · exact Iff.trans ⟨fun g => g.2 _ rfl, fun g => ⟨fun e => (by cases e), fun _ e => by cases e; exact g⟩⟩ gives_pure
/-- `next(g)`: what it does and the generator behind it. -/
def chainNext (g : Gen) : L (Out × Gen) := match g.place with
  | .over => return (.ended, g)
  | .start v => do match ← tryL (lift (srcM v)) ["BaseException"] with | .inl e => return (.raised (outX e), ⟨.over, g.lists⟩) | .inr q => loop chainTurn (q, none, g.lists)
  | .at q e => loop chainTurn (q, e, g.lists)
def ChainNextAt (g : Gen) (w : World) (s : S) (y : R (Out × Gen)) : Prop :=
  (g.place = .over → y = (.ok (.ended, g), s)) ∧
  (∀ v, g.place = .start v → Caught (fun r : R Src => Source v w s r fun q s => r = (.ok q, s)) ["BaseException"] y
    (fun e s => (e.is "StopIteration" = true → y = (.ok (.raised (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), ⟨.over, g.lists⟩), s)) ∧ (¬e.is "StopIteration" = true → y = (.ok (.raised e, ⟨.over, g.lists⟩), s)))
    fun q s => Runs (ChainTurn w) (q, none, g.lists) s y) ∧
  ∀ q e, g.place = .at q e → Runs (ChainTurn w) (q, e, g.lists) s y
theorem chainNext_iff {g w s y} : ChainNextAt g w s y ↔ Gives (chainNext g) w s y := by
  unfold ChainNextAt chainNext; obtain ⟨p, l⟩ := g; cases p with
  | over => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => (by cases e), fun _ _ e => by cases e⟩⟩ gives_pure
  | start v =>
    refine Iff.trans ⟨fun g => g.2.1 v rfl, fun g => ⟨fun e => (by cases e), fun _ e => (by cases e; exact g), fun _ _ e => by cases e⟩⟩ (caught_iff (fun _ => last_iff (source_iff fun _ _ => Iff.rfl)) (fun e s => ?_) fun _ _ => gives_loop chainTurn_iff)
    refine Iff.trans ?_ gives_pure; unfold outX stoppedX; by_cases q : e.is "StopIteration" = true
    · rw [if_pos q]; exact ⟨fun g => g.1 q, fun g => ⟨fun _ => g, fun n => absurd q n⟩⟩
    · rw [if_neg q]; exact ⟨fun g => g.2 q, fun g => ⟨fun n => absurd n q, fun _ => g⟩⟩
  | «at» q e => exact Iff.trans ⟨fun g => g.2.2 q e rfl, fun g => ⟨fun e => (by cases e), fun _ e => (by cases e), fun _ _ e => by cases e; exact g⟩⟩ (gives_loop chainTurn_iff)
/-- The generator as a caller sees it: a new one for the iterable, then n calls of next(), whatever they do; the answer is what each did, and what is in the lists then. -/
def chainTake : Nat → Gen → List V → L V
  | 0, g, l => return V.list [V.list l, V.list (g.lists.map V.list)]
  | n + 1, g, l => do let (o, g) ← chainNext g; chainTake n g (l ++ [match o with | .gave v => V.list [st "gave", v] | .ended => st "ended" | .raised e => V.list [.str (e.mro.headD []), .str e.text]])

/-! ### ProcessPoolExecutor.__init__ (:748-857) -/
structure PoolArgs where
  self : V
  maxWorkers : Option V := none
  context : Option V := none
  initializer : Option V := none
  initargs : Option V := none
  maxTasks : Option V := none
/-- The number of workers; m is max_workers. -/
def initWorkers (o m : V) : L V := do
  if m = .none then do
    let c ← fn "os.process_cpu_count"
    let c ← (do if (← is c) = true then return c else return .int 1 : L V)
    let _ ← sets o "_max_workers" c
    if (← lift isWin) = true then do
      let n ← rd o "_max_workers"
      if (← lift (lessI n 61)) = true then do let _ ← sets o "_max_workers" n; return .none else do let _ ← sets o "_max_workers" (.int 61); return .none
    else return .none
  else do
    if (← lift (leZero m)) = true then fail (builtinX "ValueError" [] (cs "max_workers must be greater than 0")) else do
      if (← lift isWin) = true then do
        if (← lift (moreI m 61)) = true then fail (builtinX "ValueError" [] (cs "max_workers must be <= 61")) else do let _ ← sets o "_max_workers" m; return .none
      else do let _ ← sets o "_max_workers" m; return .none
def InitWorkers (o m : V) (w : World) (s : S) (y : R V) : Prop :=
  (m = .none → On (w.ask "os.process_cpu_count" [] s) y fun c s => Truth c w s y fun b s =>
    let Go : V → S → Prop := fun c s => Put o "_max_workers" c w s y fun s => IsWin w s y fun b s => (b = true → ReadP o "_max_workers" w s y fun n s => LessI n 61 w s y fun b s =>
      (b = true → Put o "_max_workers" n w s y fun s => y = (.ok .none, s)) ∧ (¬b = true → Put o "_max_workers" (.int 61) w s y fun s => y = (.ok .none, s))) ∧ (¬b = true → y = (.ok .none, s))
    (b = true → Go c s) ∧ (¬b = true → Go (.int 1) s)) ∧
  (¬m = .none → LeZero m w s y fun b s => (b = true → y = (.error (builtinX "ValueError" [] (cs "max_workers must be greater than 0")), s)) ∧ (¬b = true → IsWin w s y fun b s =>
    (b = true → MoreI m 61 w s y fun b s => (b = true → y = (.error (builtinX "ValueError" [] (cs "max_workers must be <= 61")), s)) ∧ (¬b = true → Put o "_max_workers" m w s y fun s => y = (.ok .none, s))) ∧
    (¬b = true → Put o "_max_workers" m w s y fun s => y = (.ok .none, s))))
theorem initWorkers_iff {o m w s y} : InitWorkers o m w s y ↔ Gives (initWorkers o m) w s y := by
  unfold InitWorkers initWorkers; refine gives_if (step_iff (fun _ h => on_iff h) fun _ _ => ?_) (by cp)
  dsimp only; rw [bind_bind]; refine step_iff (fun _ h => truth_iff h) fun _ _ => ?_
  rw [gives_ite]; refine gives_if ?_ ?_ <;> refine Iff.trans ?_ pure_bind' <;> cp
/-- The start method, the initializer and max_tasks_per_child; i, a and m are these arguments. -/
def initChecks (o i a m : V) : L V := do
  let v ← me (← rd o "_mp_context") "get_start_method" [] [(cs "allow_none", .bool false)]
  let v ← lift (Ut.neM v (.str (cs "fork"))); let _ ← sets o "_safe_to_dynamically_spawn_children" v
  let tasks : L V := do
    let _ ← sets o "_initializer" i; let _ ← sets o "_initargs" a
    if m = .none then do let _ ← sets o "_max_tasks_per_child" m; return .none else match numOf m with
      | none => fail (builtinX "TypeError" [] (cs "max_tasks_per_child must be an integer"))
      | some n => if n ≤ 0 then fail (builtinX "ValueError" [] (cs "max_tasks_per_child must be >= 1")) else do
        let v ← me (← rd o "_mp_context") "get_start_method" [] [(cs "allow_none", .bool false)]
        if (← is (← lift (eqM v (.str (cs "fork"))))) = true then fail (builtinX "ValueError" [] (cs "max_tasks_per_child is incompatible with the 'fork' multiprocessing start method; supply a different mp_context."))
        else do let _ ← sets o "_max_tasks_per_child" m; return .none
  if i = .none then tasks else do if (← is (← fn "callable" [i])) = true then tasks else fail (builtinX "TypeError" [] (cs "initializer must be a callable"))
def InitTasks (o i a m : V) (w : World) (s : S) (y : R V) : Prop := Put o "_initializer" i w s y fun s => Put o "_initargs" a w s y fun s => (m = .none → Put o "_max_tasks_per_child" m w s y fun s => y = (.ok .none, s)) ∧
  (¬m = .none → (numOf m = none → y = (.error (builtinX "TypeError" [] (cs "max_tasks_per_child must be an integer")), s)) ∧ ∀ n, numOf m = some n → (n ≤ 0 → y = (.error (builtinX "ValueError" [] (cs "max_tasks_per_child must be >= 1")), s)) ∧
    (¬n ≤ 0 → ReadP o "_mp_context" w s y fun c s => MethK c "get_start_method" [] [(cs "allow_none", .bool false)] w s y fun v s => Compared v (.str (cs "fork")) w s y fun e s => Truth e w s y fun e s =>
      (e = true → y = (.error (builtinX "ValueError" [] (cs "max_tasks_per_child is incompatible with the 'fork' multiprocessing start method; supply a different mp_context.")), s)) ∧ (¬e = true → Put o "_max_tasks_per_child" m w s y fun s => y = (.ok .none, s))))
def InitChecks (o i a m : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mp_context" w s y fun c s => MethK c "get_start_method" [] [(cs "allow_none", .bool false)] w s y fun v s => NotSame v (.str (cs "fork")) w s y fun v s =>
  Put o "_safe_to_dynamically_spawn_children" v w s y fun s => (i = .none → InitTasks o i a m w s y) ∧ (¬i = .none → On (w.ask "callable" [i] s) y fun c s => Truth c w s y fun c s => (c = true → InitTasks o i a m w s y) ∧
    (¬c = true → y = (.error (builtinX "TypeError" [] (cs "initializer must be a callable")), s)))
theorem initChecks_iff {o i a m w s y} : InitChecks o i a m w s y ↔ Gives (initChecks o i a m) w s y := by
  unfold InitChecks initChecks
  have tasks : ∀ s, InitTasks o i a m w s y ↔ Gives (do
      let _ ← sets o "_initializer" i; let _ ← sets o "_initargs" a
      if m = .none then do let _ ← sets o "_max_tasks_per_child" m; return .none else match numOf m with
        | none => fail (builtinX "TypeError" [] (cs "max_tasks_per_child must be an integer"))
        | some n => if n ≤ 0 then fail (builtinX "ValueError" [] (cs "max_tasks_per_child must be >= 1")) else do
          let v ← me (← rd o "_mp_context") "get_start_method" [] [(cs "allow_none", .bool false)]
          if (← is (← lift (eqM v (.str (cs "fork"))))) = true then fail (builtinX "ValueError" [] (cs "max_tasks_per_child is incompatible with the 'fork' multiprocessing start method; supply a different mp_context."))
          else do let _ ← sets o "_max_tasks_per_child" m; return .none : L V) w s y := fun s => by
    unfold InitTasks; cp; rename_i s _
    cases numOf m with
    | none => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => by cases e⟩⟩ gives_raise
    | some n => refine Iff.trans ⟨fun g => g.2 n rfl, fun g => ⟨fun e => (by cases e), fun _ e => by cases e; exact g⟩⟩ ?_; cp
  dsimp only
  refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => notSame_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_if (tasks _) ?_
  exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (tasks _) gives_raise
/-- The state, the queues and the wake-up pipe; c is mp_context. -/
def initState (o c : V) : L V := do
  let _ ← sets o "_executor_manager_thread" .none
  let d ← lift (newM 0 (.dict .nil)); let _ ← sets o "_processes" d; let _ ← sets o "_shutdown_thread" (.bool false)
  let l ← fn "threading.Lock"; let _ ← sets o "_shutdown_lock" l; let l ← fn "threading.Semaphore" [.int 0]; let _ ← sets o "_idle_worker_semaphore" l
  let _ ← sets o "_broken" (.bool false); let _ ← sets o "_queue_count" (.int 0)
  let d ← lift (newM 0 (.dict .nil)); let _ ← sets o "_pending_work_items" d
  let _ ← sets o "_cancel_pending_futures" (.bool false); let _ ← sets o "_force_shutting_down" (.bool false)
  let u ← fn "_ThreadWakeup"; let _ ← sets o "_executor_manager_thread_wakeup" u
  let n ← lift (plusM "+" (← rd o "_max_workers") (.int 1))
  let x ← rd o "_mp_context"; let p ← rd o "_pending_work_items"; let u ← rd o "_executor_manager_thread_wakeup"
  let q ← fn "_SafeQueue" [] [(cs "max_size", n), (cs "ctx", x), (cs "pending_work_items", p), (cs "thread_wakeup", u)]; let _ ← sets o "_call_queue" q
  let _ ← sets (← rd o "_call_queue") "_ignore_epipe" (.bool true)
  let q ← me c "SimpleQueue"; let _ ← sets o "_result_queue" q; let q ← fn "queue.Queue"; let _ ← sets o "_work_ids" q; return .none
/-- A new empty dict -/
def NewDict {β : Type} (s : S) (_ : R β) (K : V → S → Prop) : Prop := K (newV s 0 (.dict .nil)) s
theorem newDict_iff {β : Type} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewDict s y K ↔ y = Then (newM 0 (.dict .nil) w s) k := h _ _
def InitState (o c : V) (w : World) (s : S) (y : R V) : Prop := Put o "_executor_manager_thread" .none w s y fun s => NewDict s y fun d s => Put o "_processes" d w s y fun s => Put o "_shutdown_thread" (.bool false) w s y fun s =>
  On (w.ask "threading.Lock" [] s) y fun l s => Put o "_shutdown_lock" l w s y fun s => On (w.ask "threading.Semaphore" [.int 0] s) y fun l s => Put o "_idle_worker_semaphore" l w s y fun s =>
  Put o "_broken" (.bool false) w s y fun s => Put o "_queue_count" (.int 0) w s y fun s => NewDict s y fun d s => Put o "_pending_work_items" d w s y fun s =>
  Put o "_cancel_pending_futures" (.bool false) w s y fun s => Put o "_force_shutting_down" (.bool false) w s y fun s => On (w.ask "_ThreadWakeup" [] s) y fun u s => Put o "_executor_manager_thread_wakeup" u w s y fun s =>
  ReadP o "_max_workers" w s y fun m s => PlusAt "+" m (.int 1) w s y fun n s => ReadP o "_mp_context" w s y fun x s => ReadP o "_pending_work_items" w s y fun p s => ReadP o "_executor_manager_thread_wakeup" w s y fun u s =>
  On (w.ask "_SafeQueue" [] s [(cs "max_size", n), (cs "ctx", x), (cs "pending_work_items", p), (cs "thread_wakeup", u)]) y fun q s => Put o "_call_queue" q w s y fun s =>
  ReadP o "_call_queue" w s y fun q s => Put q "_ignore_epipe" (.bool true) w s y fun s => MethK c "SimpleQueue" [] [] w s y fun q s => Put o "_result_queue" q w s y fun s =>
  On (w.ask "queue.Queue" [] s) y fun q s => Put o "_work_ids" q w s y fun s => y = (.ok .none, s)
theorem initState_iff {o c w s y} : InitState o c w s y ↔ Gives (initState o c) w s y := by
  unfold InitState initState
  repeat' first | cp1 | with_reducible refine step_iff (fun _ h => newDict_iff h) fun _ _ => ?_
/-- What follows the number of workers: mp_context c, or the one that mp.get_context() gives -/
def initRest (o c i a m : V) : L V := do
  let go : V → L V := fun c => do let _ ← sets o "_mp_context" c; let _ ← initChecks o i a m; initState o c
  if c = .none then do if m = .none then do let c ← fn "mp.get_context"; go c else do let c ← fn "mp.get_context" [.str (cs "spawn")]; go c else go c
def InitRest (o c i a m : V) (w : World) (s : S) (y : R V) : Prop :=
  let Go : V → S → Prop := fun c s => Put o "_mp_context" c w s y fun s => Behind (InitChecks o i a m w s) y fun _ s => InitState o c w s y
  (c = .none → (m = .none → On (w.ask "mp.get_context" [] s) y Go) ∧ (¬m = .none → On (w.ask "mp.get_context" [.str (cs "spawn")] s) y Go)) ∧ (¬c = .none → Go c s)
theorem initRest_iff {o c i a m w s y} : InitRest o c i a m w s y ↔ Gives (initRest o c i a m) w s y := by
  unfold InitRest initRest; dsimp only
  have go : ∀ c s, (Put o "_mp_context" c w s y fun s => Behind (InitChecks o i a m w s) y fun _ s => InitState o c w s y) ↔ Gives (do let _ ← sets o "_mp_context" c; let _ ← initChecks o i a m; initState o c : L V) w s y := fun _ _ =>
    step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => initChecks_iff) fun _ _ => initState_iff
  exact gives_if (gives_if (step_iff (fun _ h => on_iff h) go) (step_iff (fun _ h => on_iff h) go)) (go _ _)
def poolInit (a : PoolArgs) : L V := do
  let _ ← fn "_check_system_limits"; let _ ← initWorkers a.self (dflt a.maxWorkers .none)
  initRest a.self (dflt a.context .none) (dflt a.initializer .none) (dflt a.initargs (V.list [])) (dflt a.maxTasks .none)
def PoolInitAt (a : PoolArgs) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.maxWorkers .none n → ∀ c, Arg a.context .none c → ∀ i, Arg a.initializer .none i → ∀ g, Arg a.initargs (V.list []) g → ∀ m, Arg a.maxTasks .none m →
  On (w.ask "_check_system_limits" [] s) y fun _ s => Behind (InitWorkers a.self n w s) y fun _ s => InitRest a.self c i g m w s y
theorem poolInit_iff {a w s y} : PoolInitAt a w s y ↔ Gives (poolInit a) w s y := by
  unfold PoolInitAt poolInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => initWorkers_iff) fun _ _ => initRest_iff

/-! ### The thread and the processes (:859-906) -/
def startManager (o : V) : L V := do
  if (← rd o "_executor_manager_thread") = .none then do
    let rest : L V := do
      let t ← fn "_ExecutorManagerThread" [o]; let _ ← sets o "_executor_manager_thread" t; let _ ← me (← rd o "_executor_manager_thread") "start"
      let u ← rd o "_executor_manager_thread_wakeup"; let t ← rd o "_executor_manager_thread"; let _ ← lift (itemSet (.meth (cs "_threads_wakeups")) t u); return .none
    if (← is (← rd o "_safe_to_dynamically_spawn_children")) = true then rest else do let _ ← me o "_launch_processes"; rest
  else return .none
def StartManagerAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_executor_manager_thread" w s y fun t s => (t = .none → ReadP o "_safe_to_dynamically_spawn_children" w s y fun b s => Truth b w s y fun b s =>
  let Rest : S → Prop := fun s => On (w.ask "_ExecutorManagerThread" [o] s) y fun t s => Put o "_executor_manager_thread" t w s y fun s => ReadP o "_executor_manager_thread" w s y fun t s => MethK t "start" [] [] w s y fun _ s =>
    ReadP o "_executor_manager_thread_wakeup" w s y fun u s => ReadP o "_executor_manager_thread" w s y fun t s => ItemSet (.meth (cs "_threads_wakeups")) t u w s y fun s => y = (.ok .none, s)
  (b = true → Rest s) ∧ (¬b = true → MethK o "_launch_processes" [] [] w s y fun _ s => Rest s)) ∧ (¬t = .none → y = (.ok .none, s))
theorem startManager_iff {o w s y} : StartManagerAt o w s y ↔ Gives (startManager o) w s y := by unfold StartManagerAt startManager; cp
def issueT : String := "https://github.com/python/cpython/issues/90622"
def adjustCount (o : V) : L V := do
  if (← rd o "_processes") = .none then return .none else do
    if (← is (← rd o "_force_shutting_down")) = true then return .none else do
      if (← is (← me (← rd o "_idle_worker_semaphore") "acquire" [] [(cs "blocking", .bool false)])) = true then return .none else do
        let n ← lift (lenZ (← rd o "_processes")); let m ← rd o "_max_workers"
        if (← lift (below n m)) = true then do
          if (← is (← rd o "_safe_to_dynamically_spawn_children")) = true then do let _ ← me o "_spawn_process"; return .none else do
            if (← is (← rd o "_executor_manager_thread")) = true then fail (builtinX "AssertionError" [] (cs issueT)) else do let _ ← me o "_spawn_process"; return .none
        else return .none
def AdjustCountAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_processes" w s y fun p s => (p = .none → y = (.ok .none, s)) ∧ (¬p = .none → ReadP o "_force_shutting_down" w s y fun f s => Truth f w s y fun f s => (f = true → y = (.ok .none, s)) ∧
  (¬f = true → ReadP o "_idle_worker_semaphore" w s y fun q s => MethK q "acquire" [] [(cs "blocking", .bool false)] w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok .none, s)) ∧
    (¬b = true → ReadP o "_processes" w s y fun p s => LenZ p w s y fun n s => ReadP o "_max_workers" w s y fun m s => Below n m w s y fun b s =>
      (b = true → ReadP o "_safe_to_dynamically_spawn_children" w s y fun c s => Truth c w s y fun c s => (c = true → MethK o "_spawn_process" [] [] w s y fun _ s => y = (.ok .none, s)) ∧
        (¬c = true → ReadP o "_executor_manager_thread" w s y fun t s => Truth t w s y fun t s => (t = true → y = (.error (builtinX "AssertionError" [] (cs issueT)), s)) ∧ (¬t = true → MethK o "_spawn_process" [] [] w s y fun _ s => y = (.ok .none, s)))) ∧
      (¬b = true → y = (.ok .none, s)))))
theorem adjustCount_iff {o w s y} : AdjustCountAt o w s y ↔ Gives (adjustCount o) w s y := by unfold AdjustCountAt adjustCount; cp
def spawnTimes (o : V) : Nat → L V | 0 => return .none | n + 1 => do let _ ← me o "_spawn_process"; spawnTimes o n
def SpawnTimes (o : V) (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.ok .none, s)
  | n + 1, s => MethK o "_spawn_process" [] [] w s y fun _ s => SpawnTimes o w y n s
theorem spawnTimes_iff {o w y} : ∀ {n s}, SpawnTimes o w y n s ↔ Gives (spawnTimes o n) w s y
  | 0, _ => gives_pure
  | n + 1, _ => by unfold SpawnTimes spawnTimes; exact step_iff (fun _ h => methK_iff' h) fun _ _ => spawnTimes_iff
def noForkT : String := "Processes cannot be fork()ed after the thread has started, deadlock in the child processes could result."
def launchAll (o : V) : L V := do
  if (← is (← rd o "_executor_manager_thread")) = true then fail (builtinX "AssertionError" [] (cs noForkT)) else do
    let n ← lift (lenZ (← rd o "_processes")); let k ← lift (turnsM n (← rd o "_max_workers")); spawnTimes o k
def LaunchAllAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_executor_manager_thread" w s y fun t s => Truth t w s y fun t s => (t = true → y = (.error (builtinX "AssertionError" [] (cs noForkT)), s)) ∧
  (¬t = true → ReadP o "_processes" w s y fun p s => LenZ p w s y fun n s => ReadP o "_max_workers" w s y fun m s => Turns n m w s y fun k s => SpawnTimes o w y k s)
theorem launchAll_iff {o w s y} : LaunchAllAt o w s y ↔ Gives (launchAll o) w s y := by unfold LaunchAllAt launchAll; cp; exact spawnTimes_iff
def spawnProcess (o : V) : L V := do
  let a ← rd o "_mp_context"; let b ← rd o "_call_queue"; let c ← rd o "_result_queue"; let d ← rd o "_initializer"; let e ← rd o "_initargs"; let f ← rd o "_max_tasks_per_child"; let g ← rd o "_processes"
  let _ ← fn "_spawn_worker" [a, b, c, d, e, f, g]; return .none
def SpawnProcessAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mp_context" w s y fun a s => ReadP o "_call_queue" w s y fun b s => ReadP o "_result_queue" w s y fun c s => ReadP o "_initializer" w s y fun d s => ReadP o "_initargs" w s y fun e s =>
  ReadP o "_max_tasks_per_child" w s y fun f s => ReadP o "_processes" w s y fun g s => On (w.ask "_spawn_worker" [a, b, c, d, e, f, g] s) y fun _ s => y = (.ok .none, s)
theorem spawnProcess_iff {o w s y} : SpawnProcessAt o w s y ↔ Gives (spawnProcess o) w s y := by unfold SpawnProcessAt spawnProcess; cp

/-! ### submit and map (:908-967) -/
structure SubmitArgs where
  self : V
  func : V
  args : List V
  kwargs : Names
/-- `raise BrokenProcessPool(v)` for None, a bool, a number or a text v; the text of the exception is str(v). -/
def raiseBroken (v : V) : L V := if plain v = true then do let t ← lift (strA v); fail (builtinX "BrokenProcessPool" ["BrokenExecutor", "RuntimeError"] t) else fail badShape
def RaiseBroken (v : V) (w : World) (s : S) (y : R V) : Prop := (plain v = true → StrA v w s y fun t s => y = (.error (builtinX "BrokenProcessPool" ["BrokenExecutor", "RuntimeError"] t), s)) ∧ (¬plain v = true → y = (.error badShape, s))
theorem raiseBroken_iff {v w s y} : RaiseBroken v w s y ↔ Gives (raiseBroken v) w s y := by unfold RaiseBroken raiseBroken; cp
/-- What submit() does under the lock once the pool is not refused -/
def submitRest (a : SubmitArgs) : L V := do
  let f ← fn "_base.Future"; let k ← lift (newM 0 (.dict (V.list (a.kwargs.map fun p => V.list [.str p.1, p.2]))))
  let x ← fn "_WorkItem" [f, a.func, V.list a.args, k]
  let d ← rd a.self "_pending_work_items"; let n ← rd a.self "_queue_count"; let _ ← lift (itemSet d n x)
  let p ← rd (← rd a.self "_work_ids") "put"; let n ← rd a.self "_queue_count"; let _ ← app p [n]
  let n ← lift (plusM "+=" (← rd a.self "_queue_count") (.int 1)); let _ ← sets a.self "_queue_count" n
  let _ ← me (← rd a.self "_executor_manager_thread_wakeup") "wakeup"
  if (← is (← rd a.self "_safe_to_dynamically_spawn_children")) = true then do let _ ← me a.self "_adjust_process_count"; let _ ← me a.self "_start_executor_manager_thread"; return f
  else do let _ ← me a.self "_start_executor_manager_thread"; return f
def NewKw {β : Type} (kw : Names) (s : S) (_ : R β) (K : V → S → Prop) : Prop := K (newV s 0 (.dict (V.list (kw.map fun p => V.list [.str p.1, p.2])))) s
theorem newKw_iff {β : Type} {kw} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewKw kw s y K ↔ y = Then (newM 0 (.dict (V.list (kw.map fun p => V.list [.str p.1, p.2]))) w s) k := h _ _
def SubmitRest (a : SubmitArgs) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_base.Future" [] s) y fun f s => NewKw a.kwargs s y fun k s => On (w.ask "_WorkItem" [f, a.func, V.list a.args, k] s) y fun x s =>
  ReadP a.self "_pending_work_items" w s y fun d s => ReadP a.self "_queue_count" w s y fun n s => ItemSet d n x w s y fun s =>
  ReadP a.self "_work_ids" w s y fun q s => ReadP q "put" w s y fun p s => ReadP a.self "_queue_count" w s y fun n s => Called p [n] [] w s y fun _ s =>
  ReadP a.self "_queue_count" w s y fun n s => PlusAt "+=" n (.int 1) w s y fun n s => Put a.self "_queue_count" n w s y fun s => ReadP a.self "_executor_manager_thread_wakeup" w s y fun u s => MethK u "wakeup" [] [] w s y fun _ s =>
  ReadP a.self "_safe_to_dynamically_spawn_children" w s y fun b s => Truth b w s y fun b s =>
    (b = true → MethK a.self "_adjust_process_count" [] [] w s y fun _ s => MethK a.self "_start_executor_manager_thread" [] [] w s y fun _ s => y = (.ok f, s)) ∧ (¬b = true → MethK a.self "_start_executor_manager_thread" [] [] w s y fun _ s => y = (.ok f, s))
theorem submitRest_iff {a w s y} : SubmitRest a w s y ↔ Gives (submitRest a) w s y := by
  unfold SubmitRest submitRest
  repeat' first | cp1 | with_reducible refine step_iff (fun _ h => newKw_iff h) fun _ _ => ?_
def submitM (a : SubmitArgs) : L V := do
  let l ← rd a.self "_shutdown_lock"
  let v ← withL l (do
    if (← is (← rd a.self "_broken")) = true then raiseBroken (← rd a.self "_broken") else do
      if (← is (← rd a.self "_shutdown_thread")) = true then fail (builtinX "RuntimeError" [] (cs "cannot schedule new futures after shutdown")) else do
        if (← is (← lift (gP "_global_shutdown"))) = true then fail (builtinX "RuntimeError" [] (cs "cannot schedule new futures after interpreter shutdown")) else submitRest a)
  return v
def SubmitAt (a : SubmitArgs) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "_shutdown_lock" w s y fun l s => WithL l (fun s (r : R V) => ReadP a.self "_broken" w s r fun b s => Truth b w s r fun b s =>
  (b = true → ReadP a.self "_broken" w s r fun v s => RaiseBroken v w s r) ∧ (¬b = true → ReadP a.self "_shutdown_thread" w s r fun b s => Truth b w s r fun b s =>
    (b = true → r = (.error (builtinX "RuntimeError" [] (cs "cannot schedule new futures after shutdown")), s)) ∧ (¬b = true → GPAt "_global_shutdown" s r fun g s => Truth g w s r fun b s =>
      (b = true → r = (.error (builtinX "RuntimeError" [] (cs "cannot schedule new futures after interpreter shutdown")), s)) ∧ (¬b = true → SubmitRest a w s r)))) w s y fun v s => y = (.ok v, s)
theorem submitM_iff {a w s y} : SubmitAt a w s y ↔ Gives (submitM a) w s y := by
  unfold SubmitAt submitM; refine step_iff (fun _ h => readP_iff h) fun _ _ => gives_ret (withL_iff (fun _ _ => ?_) fun _ _ => gives_pure); cp <;> first | exact raiseBroken_iff | exact submitRest_iff
structure MapArgs where
  self : V
  func : V
  iterables : List V
  timeout : Option V := none
  chunksize : Option V := none
  buffersize : Option V := none
def mapM (a : MapArgs) : L V := do
  if (← lift (lessI (dflt a.chunksize (.int 1)) 1)) = true then fail (builtinX "ValueError" [] (cs "chunksize must be >= 1.")) else do
    let p ← fn "partial" [cls "_process_chunk", a.func]; let z ← fn "zip" a.iterables; let b ← fn "itertools.batched" [z, dflt a.chunksize (.int 1)]
    let r ← fn "super().map" [p, b] [(cs "timeout", dflt a.timeout .none), (cs "buffersize", dflt a.buffersize .none)]; let v ← fn "_chain_from_iterable_of_lists" [r]; return v
def MapAt (a : MapArgs) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.timeout .none t → ∀ c, Arg a.chunksize (.int 1) c → ∀ b, Arg a.buffersize .none b → LessI c 1 w s y fun l s =>
  (l = true → y = (.error (builtinX "ValueError" [] (cs "chunksize must be >= 1.")), s)) ∧ (¬l = true → On (w.ask "partial" [.meth (cs "_process_chunk"), a.func] s) y fun p s => On (w.ask "zip" a.iterables s) y fun z s => On (w.ask "itertools.batched" [z, c] s) y fun x s =>
    On (w.ask "super().map" [p, x] s [(cs "timeout", t), (cs "buffersize", b)]) y fun r s => On (w.ask "_chain_from_iterable_of_lists" [r] s) y fun v s => y = (.ok v, s))
theorem mapM_iff {a w s y} : MapAt a w s y ↔ Gives (mapM a) w s y := by unfold MapAt mapM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; cp

/-! ### shutdown, _force_shutdown and its two callers (:969-1060) -/
structure DownArgs where
  self : V
  wait : Option V := none
  cancel : Option V := none
def downRest (o t : V) : L V := do
  let _ ← sets o "_executor_manager_thread" .none; let _ ← sets o "_call_queue" .none
  let fin : L V := do let _ ← sets o "_result_queue" .none; let _ ← sets o "_processes" .none; let _ ← sets o "_executor_manager_thread_wakeup" .none; return .none
  if (← rd o "_result_queue") = .none then fin else do if (← is t) = true then do let _ ← me (← rd o "_result_queue") "close"; fin else fin
def DownRest (o t : V) (w : World) (s : S) (y : R V) : Prop := Put o "_executor_manager_thread" .none w s y fun s => Put o "_call_queue" .none w s y fun s => ReadP o "_result_queue" w s y fun q s =>
  let Fin : S → Prop := fun s => Put o "_result_queue" .none w s y fun s => Put o "_processes" .none w s y fun s => Put o "_executor_manager_thread_wakeup" .none w s y fun s => y = (.ok .none, s)
  (q = .none → Fin s) ∧ (¬q = .none → Truth t w s y fun b s => (b = true → ReadP o "_result_queue" w s y fun q s => MethK q "close" [] [] w s y fun _ s => Fin s) ∧ (¬b = true → Fin s))
theorem downRest_iff {o t w s y} : DownRest o t w s y ↔ Gives (downRest o t) w s y := by unfold DownRest downRest; cp
def shutDown (a : DownArgs) : L V := do
  let l ← rd a.self "_shutdown_lock"
  let _ ← withL l (do
    let _ ← sets a.self "_cancel_pending_futures" (dflt a.cancel (.bool false)); let _ ← sets a.self "_shutdown_thread" (.bool true)
    if (← rd a.self "_executor_manager_thread_wakeup") = .none then return V.none else do let _ ← me (← rd a.self "_executor_manager_thread_wakeup") "wakeup"; return .none)
  if (← rd a.self "_executor_manager_thread") = .none then downRest a.self (dflt a.wait (.bool true)) else do
    if (← is (dflt a.wait (.bool true))) = true then do let _ ← me (← rd a.self "_executor_manager_thread") "join"; downRest a.self (dflt a.wait (.bool true)) else downRest a.self (dflt a.wait (.bool true))
def ShutDownAt (a : DownArgs) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.wait (.bool true) t → ∀ c, Arg a.cancel (.bool false) c → ReadP a.self "_shutdown_lock" w s y fun l s =>
  WithL l (fun s (r : R V) => Put a.self "_cancel_pending_futures" c w s r fun s => Put a.self "_shutdown_thread" (.bool true) w s r fun s => ReadP a.self "_executor_manager_thread_wakeup" w s r fun u s => (u = .none → r = (.ok .none, s)) ∧
    (¬u = .none → ReadP a.self "_executor_manager_thread_wakeup" w s r fun u s => MethK u "wakeup" [] [] w s r fun _ s => r = (.ok .none, s))) w s y fun _ s =>
  ReadP a.self "_executor_manager_thread" w s y fun m s => (m = .none → DownRest a.self t w s y) ∧ (¬m = .none → Truth t w s y fun b s =>
    (b = true → ReadP a.self "_executor_manager_thread" w s y fun m s => MethK m "join" [] [] w s y fun _ s => DownRest a.self t w s y) ∧ (¬b = true → DownRest a.self t w s y))
theorem shutDown_iff {a w s y} : ShutDownAt a w s y ↔ Gives (shutDown a) w s y := by unfold ShutDownAt shutDown; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; cp <;> exact downRest_iff
/-- One turn of `for proc in processes.values():` for the text t of the operation -/
def signalOne (t : T) (p : V) : L Unit := do
  match ← tryL (do let b ← is (← me p "is_alive"); return b) ["ValueError"] with
  | .inl _ => return ()
  | .inr false => return ()
  | .inr true => do
    match ← tryL (do if t = cs "terminate" then do let _ ← me p "terminate"; return () else if t = cs "kill" then do let _ ← me p "kill"; return () else return ()) ["ProcessLookupError"] with
    | .inl _ => return () | .inr _ => return ()
def SignalOne (t : T) (p : V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun r : R Bool => MethK p "is_alive" [] [] w s r fun b s => Truth b w s r fun b s => r = (.ok b, s)) ["ValueError"] y (fun _ s => y = (.ok (), s)) fun b s => (b = false → y = (.ok (), s)) ∧
  (b = true → Caught (fun r : R Unit => (t = cs "terminate" → MethK p "terminate" [] [] w s r fun _ s => r = (.ok (), s)) ∧ (¬t = cs "terminate" → (t = cs "kill" → MethK p "kill" [] [] w s r fun _ s => r = (.ok (), s)) ∧ (¬t = cs "kill" → r = (.ok (), s))))
    ["ProcessLookupError"] y (fun _ s => y = (.ok (), s)) fun _ s => y = (.ok (), s))
theorem signalOne_iff {t p w s y} : SignalOne t p w s y ↔ Gives (signalOne t p) w s y := by
  unfold SignalOne signalOne; refine caught_iff (fun _ => ?_) (fun _ _ => gives_pure) fun b s => ?_
  · refine step_iff (fun _ h => methK_iff' h) fun _ _ => last_iff (truth_iff fun _ _ => Iff.rfl)
  · cases b
    · exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun e => by cases e⟩⟩ gives_pure
    · refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun e => (by cases e), fun _ => g⟩⟩ ?_; cp
def forceGo (o : V) (t : T) : L V := do
  let l ← rd o "_shutdown_lock"; let _ ← withL l (do let _ ← sets o "_force_shutting_down" (.bool true); return V.none)
  let rest : V → L V := fun d => do
    let _ ← me o "shutdown" [] [(cs "wait", .bool false), (cs "cancel_futures", .bool true)]
    if (← is d) = true then do let v ← me d "values"; let _ ← forL v () fun _ p => signalOne t p; return .none else return .none
  if (← is (← rd o "_processes")) = true then do let d ← me (← rd o "_processes") "copy"; rest d else do let _ ← me o "shutdown" [] [(cs "wait", .bool false), (cs "cancel_futures", .bool true)]; return .none
def ForceGo (o : V) (t : T) (w : World) (s : S) (y : R V) : Prop := ReadP o "_shutdown_lock" w s y fun l s => WithL l (fun s (r : R V) => Put o "_force_shutting_down" (.bool true) w s r fun s => r = (.ok .none, s)) w s y fun _ s =>
  ReadP o "_processes" w s y fun p s => Truth p w s y fun b s =>
    (b = true → ReadP o "_processes" w s y fun p s => MethK p "copy" [] [] w s y fun d s => MethK o "shutdown" [] [(cs "wait", .bool false), (cs "cancel_futures", .bool true)] w s y fun _ s => Truth d w s y fun b s =>
      (b = true → MethK d "values" [] [] w s y fun v s => For v () (fun _ p s r => SignalOne t p w s r) w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))) ∧
    (¬b = true → MethK o "shutdown" [] [(cs "wait", .bool false), (cs "cancel_futures", .bool true)] w s y fun _ s => y = (.ok .none, s))
theorem forceGo_iff {o t w s y} : ForceGo o t w s y ↔ Gives (forceGo o t) w s y := by unfold ForceGo forceGo; cp; exact signalOne_iff
/-- The objects of the outside can be hashed. -/
def kinds0 : Kinds := { name := fun _ => cs "AnObject" }
/-- a is self and operation. -/
def forceDown (a : V × V) : L V := match Sk.noSetX kinds0 a.2 with
  | some e => fail e
  | none => match a.2 with
    | .str t => if t = cs "terminate" ∨ t = cs "kill" then forceGo a.1 t else do let r ← lift (repA (.str t)); fail (builtinX "ValueError" [] (cs "Unsupported operation: " ++ r))
    | v => do let r ← lift (repA v); fail (builtinX "ValueError" [] (cs "Unsupported operation: " ++ r))
def ForceDownAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := (∀ e, Sk.noSetX kinds0 a.2 = some e → y = (.error e, s)) ∧ (Sk.noSetX kinds0 a.2 = none →
  (∀ t, a.2 = .str t → t = cs "terminate" ∨ t = cs "kill" → ForceGo a.1 t w s y) ∧ ((¬∃ t, a.2 = .str t ∧ (t = cs "terminate" ∨ t = cs "kill")) → RepW w y .whole a.2 s fun r s => y = (.error (builtinX "ValueError" [] (cs "Unsupported operation: " ++ r)), s)))
theorem forceDown_iff {a w s y} : ForceDownAt a w s y ↔ Gives (forceDown a) w s y := by
  unfold ForceDownAt forceDown; rw [opt_two]; cases Sk.noSetX kinds0 a.2 with
  | some e => exact gives_raise
  | none =>
    obtain ⟨o, v⟩ := a; dsimp only
    have bad : ∀ v : V, (RepW w y .whole v s fun r s => y = (.error (builtinX "ValueError" [] (cs "Unsupported operation: " ++ r)), s)) ↔ Gives (do let r ← lift (repA v); fail (builtinX "ValueError" [] (cs "Unsupported operation: " ++ r)) : L V) w s y := fun v => by cp
    cases v with
    | str t =>
      dsimp only; by_cases e : t = cs "terminate" ∨ t = cs "kill"
      · rw [if_pos e]; exact Iff.trans ⟨fun g => g.1 t rfl e, fun g => ⟨fun _ q _ => (by cases q; exact g), fun n => absurd ⟨t, rfl, e⟩ n⟩⟩ forceGo_iff
      · rw [if_neg e]; exact Iff.trans ⟨fun g => g.2 fun ⟨_, q, r⟩ => (by cases q; exact e r), fun g => ⟨fun _ q r => (by cases q; exact absurd r e), fun _ => g⟩⟩ (bad _)
    | _ => exact Iff.trans ⟨fun g => g.2 fun ⟨_, q, _⟩ => (by cases q), fun g => ⟨fun _ q _ => (by cases q), fun _ => g⟩⟩ (bad _)
/-- terminate_workers() and kill_workers(), by the operation -/
def forceBy (t : String) (o : V) : L V := do let v ← me o "_force_shutdown" [] [(cs "operation", .str (cs t))]; return v
def ForceByAt (t : String) (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_force_shutdown" [] [(cs "operation", .str (cs t))] w s y fun v s => y = (.ok v, s)
theorem forceBy_iff {t o w s y} : ForceByAt t o w s y ↔ Gives (forceBy t o) w s y := by unfold ForceByAt forceBy; cp
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp
