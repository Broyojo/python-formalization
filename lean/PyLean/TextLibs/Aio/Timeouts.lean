import PyLean.TextLibs.Aio.Flow

/-! Lib/asyncio/timeouts.py, CPython 3.15.2: Timeout, timeout() and timeout_at(), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

macro "tk" : tactic => `(tactic| repeat' first
  | with_reducible refine step_iff (fun _ h => loM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => plusAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lenZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => unpackS_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fmtA_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => itemAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lastAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => delLast_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => argsM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => ltZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => gtZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => eqZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => texts_iff h) fun _ _ => ?_
  | with_reducible exact last_iff (ltZ_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (gtZ_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (eqZ_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (hashZ_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (fmtA_iff fun _ _ => Iff.rfl)
  | cp1)

/-- A member of the enum _State of the module (:17-22) -/
abbrev stT (n : String) : V := .meth (cs ("_State." ++ n))
/-- `v.value` for a member of _State -/
def stValue (v : V) : Option T :=
  if v = stT "CREATED" then some (cs "created") else if v = stT "ENTERED" then some (cs "active") else if v = stT "EXPIRING" then some (cs "expiring") else if v = stT "EXPIRED" then some (cs "expired") else if v = stT "EXITED" then some (cs "finished") else none
/-- `{v.value}` in an f-string -/
def valueL (v : V) : L T := match stValue v with | some t => return t | none => do let x ← rd v "value"; let t ← lift (fmtA x); return t
def ValueL (v : V) (w : World) (s : S) (y : R T) : Prop := (∀ t, stValue v = some t → y = (.ok t, s)) ∧ (stValue v = none → ReadP v "value" w s y fun x s => FmtA x w s y fun t s => y = (.ok t, s))
theorem valueL_iff {v w s y} : ValueL v w s y ↔ Gives (valueL v) w s y := by unfold ValueL valueL; rw [opt_two]; cases stValue v with | some t => exact gives_pure | none => dsimp only; tk
/-- Is v the member m, or equal to it? Only an object that is no member is asked. -/
def oneState (v m : V) : L Bool := if v = m then return true else if isObj v = true ∧ stValue v = none then do let r ← fn "==" [v, m]; let b ← is r; return b else return false
def OneState (v m : V) (w : World) (s : S) (y : R Bool) : Prop := (v = m → y = (.ok true, s)) ∧ (¬v = m → (isObj v = true ∧ stValue v = none → On (w.ask "==" [v, m] s) y fun r s => Truth r w s y fun b s => y = (.ok b, s)) ∧ (¬(isObj v = true ∧ stValue v = none) → y = (.ok false, s)))
theorem oneState_iff {v m w s y} : OneState v m w s y ↔ Gives (oneState v m) w s y := by unfold OneState oneState; tk
/-- `self._state in (a, b)` -/
def inTwo (o a b : V) : L Bool := do let v ← rd o "_state"; if (← oneState v a) = true then return true else oneState v b
def InTwo (o a b : V) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "_state" w s y fun v s => Behind (OneState v a w s) y fun r s => (r = true → y = (.ok true, s)) ∧ (¬r = true → OneState v b w s y)
theorem inTwo_iff {o a b w s y} : InTwo o a b w s y ↔ Gives (inTwo o a b) w s y := by unfold InTwo inTwo; tk; exact behind_iff (fun _ => oneState_iff) fun _ _ => gives_if gives_pure oneState_iff

/-! ### Timeout (:32-141) -/
/-- a is self and when. -/
def tmInit (a : V × V) : L V := do let _ ← sets a.1 "_state" (stT "CREATED"); let _ ← sets a.1 "_timeout_handler" .none; let _ ← sets a.1 "_task" .none; let _ ← sets a.1 "_when" a.2; return .none
def TmInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_state" (stT "CREATED") w s y fun s => Put a.1 "_timeout_handler" .none w s y fun s => Put a.1 "_task" .none w s y fun s => Put a.1 "_when" a.2 w s y fun s => y = (.ok .none, s)
theorem tmInit_iff {a w s y} : TmInitAt a w s y ↔ Gives (tmInit a) w s y := by unfold TmInitAt tmInit; tk
/-- What reschedule(t) does when the old timer is cancelled -/
def tmTimer (o t : V) : L V := do
  if t = .none then do let _ ← sets o "_timeout_handler" .none; return .none else do
    let l ← fn "events.get_running_loop"; let n ← me l "time"; let c ← lift (loM t n)
    if (← is c) = true then do let f ← rd l "call_soon"; let g ← rd o "_on_timeout"; let h ← app f [g]; let _ ← sets o "_timeout_handler" h; return .none
    else do let f ← rd l "call_at"; let g ← rd o "_on_timeout"; let h ← app f [t, g]; let _ ← sets o "_timeout_handler" h; return .none
def TmTimer (o t : V) (w : World) (s : S) (y : R V) : Prop := (t = .none → Put o "_timeout_handler" .none w s y fun s => y = (.ok .none, s)) ∧
  (¬t = .none → On (w.ask "events.get_running_loop" [] s) y fun l s => MethK l "time" [] [] w s y fun n s => LoM t n w s y fun c s => Truth c w s y fun b s =>
    (b = true → ReadP l "call_soon" w s y fun f s => ReadP o "_on_timeout" w s y fun g s => Called f [g] [] w s y fun h s => Put o "_timeout_handler" h w s y fun s => y = (.ok .none, s)) ∧
    (¬b = true → ReadP l "call_at" w s y fun f s => ReadP o "_on_timeout" w s y fun g s => Called f [t, g] [] w s y fun h s => Put o "_timeout_handler" h w s y fun s => y = (.ok .none, s)))
theorem tmTimer_iff {o t w s y} : TmTimer o t w s y ↔ Gives (tmTimer o t) w s y := by unfold TmTimer tmTimer; tk
abbrev rtX (t : T) : X := builtinX "RuntimeError" [] t
/-- a is self and when. -/
def tmMove (a : V × V) : L V := do
  if (← rd a.1 "_state") = stT "ENTERED" then do
    let _ ← sets a.1 "_when" a.2
    if (← rd a.1 "_timeout_handler") = .none then tmTimer a.1 a.2 else do let h ← rd a.1 "_timeout_handler"; let _ ← me h "cancel"; tmTimer a.1 a.2
  else do
    if (← rd a.1 "_state") = stT "CREATED" then fail (rtX (cs "Timeout has not been entered")) else do let v ← rd a.1 "_state"; let t ← valueL v; fail (rtX (cs "Cannot change state of " ++ (t ++ cs " Timeout")))
def TmMoveAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_state" w s y fun v s =>
  (v = stT "ENTERED" → Put a.1 "_when" a.2 w s y fun s => ReadP a.1 "_timeout_handler" w s y fun h s => (h = .none → TmTimer a.1 a.2 w s y) ∧ (¬h = .none → ReadP a.1 "_timeout_handler" w s y fun h s => MethK h "cancel" [] [] w s y fun _ s => TmTimer a.1 a.2 w s y)) ∧
  (¬v = stT "ENTERED" → ReadP a.1 "_state" w s y fun v s => (v = stT "CREATED" → y = (.error (builtinX "RuntimeError" [] (cs "Timeout has not been entered")), s)) ∧
    (¬v = stT "CREATED" → ReadP a.1 "_state" w s y fun v s => Behind (ValueL v w s) y fun t s => y = (.error (builtinX "RuntimeError" [] (cs "Cannot change state of " ++ (t ++ cs " Timeout"))), s)))
theorem tmMove_iff {a w s y} : TmMoveAt a w s y ↔ Gives (tmMove a) w s y := by
  unfold TmMoveAt tmMove; tk <;> first | exact tmTimer_iff | exact behind_iff (fun _ => valueL_iff) fun _ _ => gives_raise
def tmExpired (o : V) : L V := do let b ← inTwo o (stT "EXPIRING") (stT "EXPIRED"); return .bool b
def TmExpiredAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (InTwo o (stT "EXPIRING") (stT "EXPIRED") w s) y fun b s => y = (.ok (.bool b), s)
theorem tmExpired_iff {o w s y} : TmExpiredAt o w s y ↔ Gives (tmExpired o) w s y := behind_iff (fun _ => inTwo_iff) fun _ _ => gives_pure
def tmShow (o : V) (u : T) : L V := do let v ← rd o "_state"; let t ← valueL v; return .str (cs "<Timeout [" ++ (t ++ (cs "]" ++ (u ++ cs ">"))))
def TmShow (o : V) (u : T) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s => Behind (ValueL v w s) y fun t s => y = (.ok (.str (cs "<Timeout [" ++ (t ++ (cs "]" ++ (u ++ cs ">"))))), s)
theorem tmShow_iff {o u w s y} : TmShow o u w s y ↔ Gives (tmShow o u) w s y := by unfold TmShow tmShow; tk; exact behind_iff (fun _ => valueL_iff) fun _ _ => gives_pure
def tmRepr (o : V) : L V := do
  if (← rd o "_state") = stT "ENTERED" then do
    if (← rd o "_when") = .none then tmShow o (cs " when=None") else do let t ← rd o "_when"; let r ← fn "round" [t, .int 3]; let u ← lift (fmtA r); tmShow o (cs " when=" ++ u)
  else tmShow o []
def TmReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s =>
  (v = stT "ENTERED" → ReadP o "_when" w s y fun t s => (t = .none → TmShow o (cs " when=None") w s y) ∧ (¬t = .none → ReadP o "_when" w s y fun t s => On (w.ask "round" [t, .int 3] s) y fun r s => FmtA r w s y fun u s => TmShow o (cs " when=" ++ u) w s y)) ∧
  (¬v = stT "ENTERED" → TmShow o [] w s y)
theorem tmRepr_iff {o w s y} : TmReprAt o w s y ↔ Gives (tmRepr o) w s y := by unfold TmReprAt tmRepr; tk <;> exact tmShow_iff
/-- The body of __aenter__() -/
def tmEnter (o : V) : L V := do
  if (← rd o "_state") = stT "CREATED" then do
    let t ← fn "tasks.current_task"
    if t = .none then fail (rtX (cs "Timeout should be used inside a task")) else do
      let _ ← sets o "_state" (stT "ENTERED"); let _ ← sets o "_task" t; let t ← rd o "_task"; let c ← me t "cancelling"; let _ ← sets o "_cancelling" c
      let f ← rd o "reschedule"; let n ← rd o "_when"; let _ ← app f [n]; return o
  else fail (rtX (cs "Timeout has already been entered"))
def TmEnterAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s =>
  (v = stT "CREATED" → On (w.ask "tasks.current_task" [] s) y fun t s => (t = .none → y = (.error (builtinX "RuntimeError" [] (cs "Timeout should be used inside a task")), s)) ∧
    (¬t = .none → Put o "_state" (stT "ENTERED") w s y fun s => Put o "_task" t w s y fun s => ReadP o "_task" w s y fun t s => MethK t "cancelling" [] [] w s y fun c s => Put o "_cancelling" c w s y fun s =>
      ReadP o "reschedule" w s y fun f s => ReadP o "_when" w s y fun n s => Called f [n] [] w s y fun _ s => y = (.ok o, s))) ∧
  (¬v = stT "CREATED" → y = (.error (builtinX "RuntimeError" [] (cs "Timeout has already been entered")), s))
theorem tmEnter_iff {o w s y} : TmEnterAt o w s y ↔ Gives (tmEnter o) w s y := by unfold TmEnterAt tmEnter; tk
structure ExitArgs where
  self : V
  et : V
  ev : V
  tb : V
/-- `raise TimeoutError from v`: what is raised, and its cause, are written down. -/
def raiseFrom (v : V) : L V := if isObj v = true ∨ v = .none ∨ (asX v).isSome = true then do let _ ← fn "raise from" [excObj (builtinX "TimeoutError" ["OSError"] []), v]; fail (builtinX "TimeoutError" ["OSError"] []) else fail (typeX (cs "exception causes must derive from BaseException"))
def RaiseFrom (v : V) (w : World) (s : S) (y : R V) : Prop := (isObj v = true ∨ v = .none ∨ (asX v).isSome = true → On (w.ask "raise from" [excObj (builtinX "TimeoutError" ["OSError"] []), v] s) y fun _ s => y = (.error (builtinX "TimeoutError" ["OSError"] []), s)) ∧
  (¬(isObj v = true ∨ v = .none ∨ (asX v).isSome = true) → y = (.error (typeX (cs "exception causes must derive from BaseException")), s))
theorem raiseFrom_iff {v w s y} : RaiseFrom v w s y ↔ Gives (raiseFrom v) w s y := by unfold RaiseFrom raiseFrom; tk
/-- The exception of the block, when the cancellation was the timeout's own -/
def tmOwn (a : ExitArgs) : L V := do
  if (← is (← fn "issubclass" [a.et, cls "CancelledError"])) = true then raiseFrom a.ev
  else if a.ev = .none then return .none else do
    let _ ← me a.self "_insert_timeout_error" [a.ev]
    if (← is (← fn "isinstance" [a.ev, cls "ExceptionGroup"])) = true then do let l ← rd a.ev "exceptions"; let _ ← forL l () fun _ e => (do let _ ← me a.self "_insert_timeout_error" [e]; return () : L Unit); return .none
    else return .none
def TmOwn (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := On (w.ask "issubclass" [a.et, .meth (cs "CancelledError")] s) y fun c s => Truth c w s y fun b s => (b = true → RaiseFrom a.ev w s y) ∧
  (¬b = true → (a.ev = .none → y = (.ok .none, s)) ∧ (¬a.ev = .none → MethK a.self "_insert_timeout_error" [a.ev] [] w s y fun _ s => On (w.ask "isinstance" [a.ev, .meth (cs "ExceptionGroup")] s) y fun g s => Truth g w s y fun b s =>
    (b = true → ReadP a.ev "exceptions" w s y fun l s => For l () (fun _ e s r => MethK a.self "_insert_timeout_error" [e] [] w s r fun _ s => r = (.ok (), s)) w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))))
theorem tmOwn_iff {a w s y} : TmOwn a w s y ↔ Gives (tmOwn a) w s y := by unfold TmOwn tmOwn; tk; exact raiseFrom_iff
/-- What __aexit__() does behind the timer -/
def tmLeft (a : ExitArgs) : L V := do
  if (← rd a.self "_state") = stT "EXPIRING" then do
    let _ ← sets a.self "_state" (stT "EXPIRED"); let t ← rd a.self "_task"; let n ← me t "uncancel"; let c ← rd a.self "_cancelling"
    if (← is (← lift (loM n c))) = true then (if a.et = .none then return .none else tmOwn a) else return .none
  else do if (← rd a.self "_state") = stT "ENTERED" then do let _ ← sets a.self "_state" (stT "EXITED"); return .none else return .none
def TmLeft (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "_state" w s y fun v s =>
  (v = stT "EXPIRING" → Put a.self "_state" (stT "EXPIRED") w s y fun s => ReadP a.self "_task" w s y fun t s => MethK t "uncancel" [] [] w s y fun n s => ReadP a.self "_cancelling" w s y fun c s => LoM n c w s y fun b s => Truth b w s y fun b s =>
    (b = true → (a.et = .none → y = (.ok .none, s)) ∧ (¬a.et = .none → TmOwn a w s y)) ∧ (¬b = true → y = (.ok .none, s))) ∧
  (¬v = stT "EXPIRING" → ReadP a.self "_state" w s y fun v s => (v = stT "ENTERED" → Put a.self "_state" (stT "EXITED") w s y fun s => y = (.ok .none, s)) ∧ (¬v = stT "ENTERED" → y = (.ok .none, s)))
theorem tmLeft_iff {a w s y} : TmLeft a w s y ↔ Gives (tmLeft a) w s y := by unfold TmLeft tmLeft; tk; exact tmOwn_iff
/-- The body of __aexit__(); tb is not looked at. -/
def tmExit (a : ExitArgs) : L V := do
  if (← inTwo a.self (stT "ENTERED") (stT "EXPIRING")) = true then do
    if (← rd a.self "_timeout_handler") = .none then tmLeft a else do let h ← rd a.self "_timeout_handler"; let _ ← me h "cancel"; let _ ← sets a.self "_timeout_handler" .none; tmLeft a
  else fail assertN
def TmExitAt (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := Behind (InTwo a.self (stT "ENTERED") (stT "EXPIRING") w s) y fun b s =>
  (b = true → ReadP a.self "_timeout_handler" w s y fun h s => (h = .none → TmLeft a w s y) ∧ (¬h = .none → ReadP a.self "_timeout_handler" w s y fun h s => MethK h "cancel" [] [] w s y fun _ s => Put a.self "_timeout_handler" .none w s y fun s => TmLeft a w s y)) ∧
  (¬b = true → y = (.error (builtinX "AssertionError" [] []), s))
theorem tmExit_iff {a w s y} : TmExitAt a w s y ↔ Gives (tmExit a) w s y := by unfold TmExitAt tmExit; refine behind_iff (fun _ => inTwo_iff) fun _ _ => ?_; tk <;> exact tmLeft_iff
/-- _on_timeout() -/
def tmFire (o : V) : L V := do
  if (← rd o "_state") = stT "ENTERED" then do let t ← rd o "_task"; let _ ← me t "cancel"; let _ ← sets o "_state" (stT "EXPIRING"); let _ ← sets o "_timeout_handler" .none; return .none else fail assertN
def TmFireAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s =>
  (v = stT "ENTERED" → ReadP o "_task" w s y fun t s => MethK t "cancel" [] [] w s y fun _ s => Put o "_state" (stT "EXPIRING") w s y fun s => Put o "_timeout_handler" .none w s y fun s => y = (.ok .none, s)) ∧
  (¬v = stT "ENTERED" → y = (.error (builtinX "AssertionError" [] []), s))
theorem tmFire_iff {o w s y} : TmFireAt o w s y ↔ Gives (tmFire o) w s y := by unfold TmFireAt tmFire; tk
/-- One turn of the while of _insert_timeout_error(); e is exc_val. -/
def chainTurn (e : V) : L (V ⊕ V) := do
  if (← rd e "__context__") = .none then return .inr .none else do
    let c ← rd e "__context__"
    if (← is (← fn "isinstance" [c, cls "CancelledError"])) = true then do
      let t ← fn "TimeoutError"; let x ← rd e "__context__"; let _ ← sets t "__context__" x; let _ ← sets t "__cause__" x; let _ ← sets e "__context__" t; return .inr .none
    else do let n ← rd e "__context__"; return .inl n
def ChainTurn (w : World) (e : V) (s : S) (y : R (V ⊕ V)) : Prop := ReadP e "__context__" w s y fun c s => (c = .none → y = (.ok (.inr .none), s)) ∧ (¬c = .none → ReadP e "__context__" w s y fun c s => On (w.ask "isinstance" [c, .meth (cs "CancelledError")] s) y fun i s => Truth i w s y fun b s =>
  (b = true → On (w.ask "TimeoutError" [] s) y fun t s => ReadP e "__context__" w s y fun x s => Put t "__context__" x w s y fun s => Put t "__cause__" x w s y fun s => Put e "__context__" t w s y fun s => y = (.ok (.inr .none), s)) ∧
  (¬b = true → ReadP e "__context__" w s y fun n s => y = (.ok (.inl n), s)))
def tmChain (e : V) : L V := loop chainTurn e
def TmChainAt (e : V) (w : World) (s : S) (y : R V) : Prop := Runs (ChainTurn w) e s y
theorem tmChain_iff {e w s y} : TmChainAt e w s y ↔ Gives (tmChain e) w s y := gives_loop fun _ _ _ => by unfold ChainTurn chainTurn; tk

/-! ### timeout() and timeout_at() (:144-183) -/
def tmAfter (d : V) : L V := do
  let l ← fn "events.get_running_loop"
  if d = .none then do let t ← fn "Timeout" [.none]; return t else do let n ← me l "time"; let u ← lift (plusM "+" n d); let t ← fn "Timeout" [u]; return t
def TmAfterAt (d : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "events.get_running_loop" [] s) y fun l s => (d = .none → On (w.ask "Timeout" [.none] s) y fun t s => y = (.ok t, s)) ∧
  (¬d = .none → MethK l "time" [] [] w s y fun n s => PlusAt "+" n d w s y fun u s => On (w.ask "Timeout" [u] s) y fun t s => y = (.ok t, s))
theorem tmAfter_iff {d w s y} : TmAfterAt d w s y ↔ Gives (tmAfter d) w s y := by unfold TmAfterAt tmAfter; tk
def tmAt (t : V) : L V := do let v ← fn "Timeout" [t]; return v
def TmAtAt (t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Timeout" [t] s) y fun v s => y = (.ok v, s)
theorem tmAt_iff {t w s y} : TmAtAt t w s y ↔ Gives (tmAt t) w s y := by unfold TmAtAt tmAt; tk

/-! ### An exception of the block is never swallowed -/
/-- Each answer of p is one of P. -/
def Only (P : V → Prop) (p : L V) : Prop := ∀ w s v s', Gives p w s (.ok v, s') → P v
theorem only_bind {α : Type} {P} {m : L α} {k : α → L V} (h : ∀ a, Only P (k a)) : Only P (m >>= k) := fun w s v s' g => by
  obtain ⟨r, _, e⟩ := (behind_iff (A := fun r => Gives m w s r) (K := fun a s => Gives (k a) w s (.ok v, s')) (fun _ => Iff.rfl) fun _ _ => Iff.rfl).2 g
  rcases r with ⟨e' | a, t⟩
  · have : (Except.ok v, s') = (Except.error e', t) := e.1 _ _ rfl
    cases this
  · exact h a w t v s' (e.2 _ _ rfl)
theorem only_pure {P : V → Prop} {v} (h : P v) : Only P (return v) := fun w s v' s' g => by have := (gives_pure (w := w) (s := s)).2 g; cases this; exact h
theorem only_fail {P : V → Prop} {e} : Only P (fail e) := fun w s v' s' g => by have := (gives_raise (w := w) (s := s)).2 g; cases this
theorem only_if {P : V → Prop} {c : Prop} [Decidable c] {p q : L V} (h : Only P p) (g : Only P q) : Only P (if c then p else q) := by split <;> assumption
macro "ok" : tactic => `(tactic| repeat' first | with_reducible exact only_pure rfl | with_reducible exact only_fail | with_reducible refine only_if ?_ ?_ | with_reducible refine only_bind fun _ => ?_)
theorem tmExit_only (a : ExitArgs) : Only (· = .none) (tmExit a) := by
  have h : Only (· = .none) (tmLeft a) := by unfold tmLeft tmOwn raiseFrom; ok
  unfold tmExit; ok <;> exact h
/-- __aexit__() gives None whenever it gives something, so `async with` lets the exception of the block go on; the law of tmExit says when a TimeoutError takes its place. -/
def NeverSwallows : Prop := ∀ a w s v s', TmExitAt a w s (.ok v, s') → v = .none
theorem neverSwallows : NeverSwallows := fun a _ _ _ _ g => tmExit_only a _ _ _ _ (tmExit_iff.1 g)

/-! ### The coroutines -/
/-- The call of Timeout.__aenter__(), whose coroutine is awaited when the second part of a is true -/
def tmEnterC (a : V × Bool) : L V := coF "Timeout.__aenter__" id tmEnter a
abbrev TmEnterC : V × Bool → World → S → R V → Prop := CoAt "Timeout.__aenter__" id TmEnterAt
theorem tmEnterC_iff {a w s y} : TmEnterC a w s y ↔ Gives (tmEnterC a) w s y := coF_iff tmEnter_iff
/-- The call of Timeout.__aexit__(), whose coroutine is awaited when the second part of a is true -/
def tmExitC (a : ExitArgs × Bool) : L V := coF "Timeout.__aexit__" id tmExit a
abbrev TmExitC : ExitArgs × Bool → World → S → R V → Prop := CoAt "Timeout.__aexit__" id TmExitAt
theorem tmExitC_iff {a w s y} : TmExitC a w s y ↔ Gives (tmExitC a) w s y := coF_iff tmExit_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
