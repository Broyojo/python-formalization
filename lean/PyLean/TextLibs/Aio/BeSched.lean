import PyLean.TextLibs.Aio.BeBase

/-! Lib/asyncio/base_events.py, CPython 3.15.2: how BaseEventLoop takes callbacks and timers, and one round of the loop, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### Small parts -/
/-- `max(a, b)`: b only when `b > a` is true -/
def maxOf (a b : V) : L V := do let c ← lift (gtZ b a); let t ← lift (truthM c); if t = true then return b else return a
def MaxOf (a b : V) (w : World) (s : S) (y : R V) : Prop := GtZ b a w s y fun c s => Truth c w s y fun t s => (t = true → y = (.ok (b), s)) ∧ (¬t = true → y = (.ok (a), s))
theorem maxOf_iff {a b w s y} : MaxOf a b w s y ↔ Gives (maxOf a b) w s y := by
  unfold MaxOf maxOf; exact step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)
/-- `c / n` for two ints, n not 0: the nearest float; a quotient that no float can hold is an OverflowError (Objects/longobject.c:4607-4858). -/
def divM (c n : Int) : M V := if (F64.ofRat ((c : Rat) / (n : Rat))).isInf = true then raise (builtinX "OverflowError" ["ArithmeticError"] (cs "integer division result too large for a float")) else return fltV (F64.ofRat ((c : Rat) / (n : Rat)))
def DivAt {β : Type} (c n : Int) (_ : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ((F64.ofRat ((c : Rat) / (n : Rat))).isInf = true → y = (.error (builtinX "OverflowError" ["ArithmeticError"] (cs "integer division result too large for a float")), s)) ∧
  (¬(F64.ofRat ((c : Rat) / (n : Rat))).isInf = true → K (fltV (F64.ofRat ((c : Rat) / (n : Rat)))) s)
theorem divM_iff {β : Type} {c n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : DivAt c n w s y K ↔ y = Then (divM c n w s) k := by
  unfold DivAt divM; rw [ite_run, then_ite]; exact if_iff Iff.rfl (h _ _)
/-- 0.5 -/
def halfV : V := fltV (F64.ofBits 0x3FE0000000000000)
/-- `p(k-1)`, ..., `p(0)`: the body of `for i in range(k):`, which does not look at i -/
def turnOf (p : L Unit) (k : Nat) : L (Nat ⊕ Unit) := match k with | 0 => return .inr () | k + 1 => do let _ ← p; return .inl k
def TurnOf (P : S → R Unit → Prop) (_ : World) (k : Nat) (s : S) (y : R (Nat ⊕ Unit)) : Prop := (k = 0 → y = (.ok (.inr ()), s)) ∧ ∀ j, k = j + 1 → Behind (P s) y fun _ s => y = (.ok (.inl j), s)
theorem turnOf_iff {P p w k s y} (h : ∀ s r, P s r ↔ Gives p w s r) : TurnOf P w k s y ↔ Gives (turnOf p k) w s y := by
  unfold TurnOf turnOf; cases k with
  | zero => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => by cases e⟩⟩ gives_pure
  | succ k => exact Iff.trans ⟨fun g => g.2 k rfl, fun g => ⟨fun e => (by cases e), fun _ e => by cases e; exact g⟩⟩ (behind_iff (h s) fun _ _ => gives_pure)

/-! ### What is asked before a callback is taken (:553-555, 841-873) -/
def beClosed (o : V) : L V := do let c ← flagL o "_closed"; if c = true then fail (rtX (cs "Event loop is closed")) else return .none
def BeClosed (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_closed" w s) y fun c s => (c = true → y = (.error (rtX (cs "Event loop is closed")), s)) ∧ (¬c = true → y = (.ok (.none), s))
theorem beClosed_iff {o w s y} : BeClosed o w s y ↔ Gives (beClosed o) w s y := by
  unfold BeClosed beClosed; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_raise) (gives_pure)
/-- What is behind the test for a coroutine. a is self, callback and method. -/
def beNoCall (a : V × V × V) : L V := do let c ← fn "callable" [a.2.1] []; let b ← lift (truthM c); if b = true then return .none else do let m ← lift (fmtA a.2.2); let r ← lift (repA a.2.1); fail (typeX (cs "a callable object was expected by " ++ (m ++ (cs "(), got " ++ r))))
def BeNoCall (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "callable" [a.2.1] s []) y fun c s => Truth c w s y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → FmtA a.2.2 w s y fun m s => RepW w y .whole a.2.1 s fun r s => y = (.error (typeX (cs "a callable object was expected by " ++ (m ++ (cs "(), got " ++ r)))), s))
theorem beNoCall_iff {a w s y} : BeNoCall a w s y ↔ Gives (beNoCall a) w s y := by
  unfold BeNoCall beNoCall; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
def beNoCoro (m : V) : L V := do let t ← lift (fmtA m); fail (typeX (cs "coroutines cannot be used with " ++ (t ++ cs "()")))
def BeNoCoro (m : V) (w : World) (s : S) (y : R V) : Prop := FmtA m w s y fun t s => y = (.error (typeX (cs "coroutines cannot be used with " ++ (t ++ cs "()"))), s)
theorem beNoCoro_iff {m w s y} : BeNoCoro m w s y ↔ Gives (beNoCoro m) w s y := by
  unfold BeNoCoro beNoCoro; exact step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise
/-- _check_callback(); a is self, callback and method. -/
def beCallback (a : V × V × V) : L V := do let c ← fn "coroutines.iscoroutine" [a.2.1] []; let b ← lift (truthM c); if b = true then beNoCoro a.2.2 else do let f ← fn "coroutines._iscoroutinefunction" [a.2.1] []; let g ← lift (truthM f); if g = true then beNoCoro a.2.2 else beNoCall a
def BeCallback (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "coroutines.iscoroutine" [a.2.1] s []) y fun c s => Truth c w s y fun b s => (b = true → BeNoCoro a.2.2 w s y) ∧ (¬b = true → On (w.ask "coroutines._iscoroutinefunction" [a.2.1] s []) y fun f s => Truth f w s y fun g s => (g = true → BeNoCoro a.2.2 w s y) ∧ (¬g = true → BeNoCall a w s y))
theorem beCallback_iff {a w s y} : BeCallback a w s y ↔ Gives (beCallback a) w s y := by
  unfold BeCallback beCallback; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (beNoCoro_iff) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (beNoCoro_iff) (beNoCall_iff))
/-- _check_thread() -/
def beThread (o : V) : L V := do let t ← rd o "_thread_id"; if t = .none then return .none else do let i ← fn "threading.get_ident" [] []; let t ← rd o "_thread_id"; let d ← lift (Ut.neM i t); let b ← lift (truthM d); if b = true then fail (rtX (cs "Non-thread-safe operation invoked on an event loop other than the current one")) else return .none
def BeThread (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_thread_id" w s y fun t s => (t = .none → y = (.ok (.none), s)) ∧ (¬t = .none → On (w.ask "threading.get_ident" [] s []) y fun i s => ReadP o "_thread_id" w s y fun t s => NotSame i t w s y fun d s => Truth d w s y fun b s => (b = true → y = (.error (rtX (cs "Non-thread-safe operation invoked on an event loop other than the current one")), s)) ∧ (¬b = true → y = (.ok (.none), s)))
theorem beThread_iff {o w s y} : BeThread o w s y ↔ Gives (beThread o) w s y := by
  unfold BeThread beThread; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => notSame_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (gives_pure))

/-! ### call_soon(), call_soon_threadsafe(), call_at(), call_later() (:780-839, 851-856, 875-887) -/
/-- `if h._source_traceback: del h._source_traceback[-1]` -/
def cutLast (h : V) : L Unit := do let b ← flagL h "_source_traceback"; whenL b (do let t ← rd h "_source_traceback"; let _ ← lift (delLast t); return ())
def CutLast (h : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (FlagL h "_source_traceback" w s) y fun b s => WhenL b (fun s z' => ReadP h "_source_traceback" w s z' fun t s => DelLast t w s z' fun _ s => z' = (.ok (()), s)) s y
theorem cutLast_iff {h w s y} : CutLast h w s y ↔ Gives (cutLast h) w s y := by
  unfold CutLast cutLast; exact behind_iff (fun _ => flagL_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => delLast_iff h) fun _ _ => gives_pure
structure SoonBy where
  self : V
  callback : V
  args : V
  context : V
/-- _call_soon(callback, args, context) -/
def bePut (a : SoonBy) : L V := do let h ← fn "events.Handle" [a.callback, a.args, a.self, a.context] []; let _ ← cutLast h; let q ← rd a.self "_ready"; let _ ← me q "append" [h] []; return h
def BePut (a : SoonBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask "events.Handle" [a.callback, a.args, a.self, a.context] s []) y fun h s => Behind (CutLast h w s) y fun _ s => ReadP a.self "_ready" w s y fun q s => MethK q "append" [h] [] w s y fun _ s => y = (.ok (h), s)
theorem bePut_iff {a w s y} : BePut a w s y ↔ Gives (bePut a) w s y := by
  unfold BePut bePut; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => cutLast_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- self, the callback, *args as a tuple, and context, when it is given -/
structure CallBy where
  self : V
  callback : V
  args : List V
  context : Option V
/-- `if self._debug:` and the checks of it; t says whether the thread is looked at -/
def beChecked (o f : V) (n : String) (t : Bool) : L Unit := do let d ← flagL o "_debug"; whenL d (do let _ ← whenL t (do let _ ← me o "_check_thread" [] []; return ()); let _ ← me o "_check_callback" [f, st n] []; return ())
def BeChecked (o f : V) (n : String) (t : Bool) (w : World) (s : S) (y : R Unit) : Prop := Behind (FlagL o "_debug" w s) y fun d s => WhenL d (fun s z' => Behind (WhenL t (fun s z' => MethK o "_check_thread" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) z' fun _ s => MethK o "_check_callback" [f, st n] [] w s z' fun _ s => z' = (.ok (()), s)) s y
theorem beChecked_iff {o f n t w s y} : BeChecked o f n t w s y ↔ Gives (beChecked o f n t) w s y := by
  unfold BeChecked beChecked; exact behind_iff (fun _ => flagL_iff) fun _ _ => whenL_iff fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- call_soon(callback, *args, context=None) -/
def beSoon (a : CallBy) : L V := do let _ ← me a.self "_check_closed" [] []; let _ ← beChecked a.self a.callback "call_soon" true; let x := dflt a.context .none; let h ← me a.self "_call_soon" [a.callback, V.list a.args, x] []; let _ ← cutLast h; return h
def BeSoon (a : CallBy) (w : World) (s : S) (y : R V) : Prop := MethK a.self "_check_closed" [] [] w s y fun _ s => Behind (BeChecked a.self a.callback "call_soon" true w s) y fun _ s => ∀ x, Arg a.context .none x → MethK a.self "_call_soon" [a.callback, V.list a.args, x] [] w s y fun h s => Behind (CutLast h w s) y fun _ s => y = (.ok (h), s)
theorem beSoon_iff {a w s y} : BeSoon a w s y ↔ Gives (beSoon a) w s y := by
  unfold BeSoon beSoon; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => beChecked_iff) fun _ _ => (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => cutLast_iff) fun _ _ => gives_pure)
/-- call_soon_threadsafe(callback, *args, context=None) -/
def beSafe (a : CallBy) : L V := do let _ ← me a.self "_check_closed" [] []; let _ ← beChecked a.self a.callback "call_soon_threadsafe" false; let x := dflt a.context .none; let h ← fn "events._ThreadSafeHandle" [a.callback, V.list a.args, a.self, x] []; let q ← rd a.self "_ready"; let _ ← me q "append" [h] []; let _ ← cutLast h; let _ ← cutLast h; let _ ← me a.self "_write_to_self" [] []; return h
def BeSafe (a : CallBy) (w : World) (s : S) (y : R V) : Prop := MethK a.self "_check_closed" [] [] w s y fun _ s => Behind (BeChecked a.self a.callback "call_soon_threadsafe" false w s) y fun _ s => ∀ x, Arg a.context .none x → On (w.ask "events._ThreadSafeHandle" [a.callback, V.list a.args, a.self, x] s []) y fun h s => ReadP a.self "_ready" w s y fun q s => MethK q "append" [h] [] w s y fun _ s => Behind (CutLast h w s) y fun _ s => Behind (CutLast h w s) y fun _ s => MethK a.self "_write_to_self" [] [] w s y fun _ s => y = (.ok (h), s)
theorem beSafe_iff {a w s y} : BeSafe a w s y ↔ Gives (beSafe a) w s y := by
  unfold BeSafe beSafe; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => beChecked_iff) fun _ _ => (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => cutLast_iff) fun _ _ => behind_iff (fun _ => cutLast_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- call_at(when, callback, *args, context=None). The time, or the delay, and the rest -/
def beAt (a : V × CallBy) : L V := do if a.1 = .none then fail (typeX (cs "when cannot be None")) else do let _ ← me a.2.self "_check_closed" [] []; let _ ← beChecked a.2.self a.2.callback "call_at" true; let x := dflt a.2.context .none; let h ← fn "events.TimerHandle" [a.1, a.2.callback, V.list a.2.args, a.2.self, x] []; let _ ← cutLast h; let q ← rd a.2.self "_scheduled"; let _ ← fn "heapq.heappush" [q, h] []; let _ ← sets h "_scheduled" (.bool true); return h
def BeAt (a : V × CallBy) (w : World) (s : S) (y : R V) : Prop := (a.1 = .none → y = (.error (typeX (cs "when cannot be None")), s)) ∧ (¬a.1 = .none → MethK a.2.self "_check_closed" [] [] w s y fun _ s => Behind (BeChecked a.2.self a.2.callback "call_at" true w s) y fun _ s => ∀ x, Arg a.2.context .none x → On (w.ask "events.TimerHandle" [a.1, a.2.callback, V.list a.2.args, a.2.self, x] s []) y fun h s => Behind (CutLast h w s) y fun _ s => ReadP a.2.self "_scheduled" w s y fun q s => On (w.ask "heapq.heappush" [q, h] s []) y fun _ s => Put h "_scheduled" (.bool true) w s y fun s => y = (.ok (h), s))
theorem beAt_iff {a w s y} : BeAt a w s y ↔ Gives (beAt a) w s y := by
  unfold BeAt beAt; exact gives_if (gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => beChecked_iff) fun _ _ => (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => cutLast_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
/-- call_later(delay, callback, *args, context=None) -/
def beLater (a : V × CallBy) : L V := do if a.1 = .none then fail (typeX (cs "delay must not be None")) else do let f ← rd a.2.self "call_at"; let n ← me a.2.self "time" [] []; let u ← lift (plusM "+" n a.1); let x := dflt a.2.context .none; let h ← app f (u :: a.2.callback :: a.2.args) [(cs "context", x)]; let _ ← cutLast h; return h
def BeLater (a : V × CallBy) (w : World) (s : S) (y : R V) : Prop := (a.1 = .none → y = (.error (typeX (cs "delay must not be None")), s)) ∧ (¬a.1 = .none → ReadP a.2.self "call_at" w s y fun f s => MethK a.2.self "time" [] [] w s y fun n s => PlusAt "+" n a.1 w s y fun u s => ∀ x, Arg a.2.context .none x → Called f (u :: a.2.callback :: a.2.args) [(cs "context", x)] w s y fun h s => Behind (CutLast h w s) y fun _ s => y = (.ok (h), s))
theorem beLater_iff {a w s y} : BeLater a w s y ↔ Gives (beLater a) w s y := by
  unfold BeLater beLater; exact gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => cutLast_iff) fun _ _ => gives_pure))

/-! ### _add_callback(), _add_callback_signalsafe(), _timer_handle_cancelled(), time() (:771-778, 1975-1988) -/
/-- a is self and the handle. -/
def beAdd (a : V × V) : L V := do let c ← flagL a.2 "_cancelled"; if c = true then return .none else do let q ← rd a.1 "_ready"; let _ ← me q "append" [a.2] []; return .none
def BeAdd (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.2 "_cancelled" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → ReadP a.1 "_ready" w s y fun q s => MethK q "append" [a.2] [] w s y fun _ s => y = (.ok (.none), s))
theorem beAdd_iff {a w s y} : BeAdd a w s y ↔ Gives (beAdd a) w s y := by
  unfold BeAdd beAdd; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
def beAddSig (a : V × V) : L V := do let _ ← me a.1 "_add_callback" [a.2] []; let _ ← me a.1 "_write_to_self" [] []; return .none
def BeAddSig (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_add_callback" [a.2] [] w s y fun _ s => MethK a.1 "_write_to_self" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem beAddSig_iff {a w s y} : BeAddSig a w s y ↔ Gives (beAddSig a) w s y := by
  unfold BeAddSig beAddSig; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
def beTimerGone (a : V × V) : L V := do let c ← flagL a.2 "_scheduled"; if c = true then do let n ← rd a.1 "_timer_cancelled_count"; let i ← lift (intL n); let _ ← sets a.1 "_timer_cancelled_count" (.int (i + 1)); return .none else return .none
def BeTimerGone (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.2 "_scheduled" w s) y fun c s => (c = true → ReadP a.1 "_timer_cancelled_count" w s y fun n s => IntIs n s y fun i s => Put a.1 "_timer_cancelled_count" (.int (i + 1)) w s y fun s => y = (.ok (.none), s)) ∧ (¬c = true → y = (.ok (.none), s))
theorem beTimerGone_iff {a w s y} : BeTimerGone a w s y ↔ Gives (beTimerGone a) w s y := by
  unfold BeTimerGone beTimerGone; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)
def beTime (_u : V) : L V := fn "time.monotonic" [] [] >>= fun t => return t
def BeTime (_u : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "time.monotonic" [] s []) y fun t s => y = (.ok (t), s)
theorem beTime_iff {_u w s y} : BeTime _u w s y ↔ Gives (beTime _u) w s y := by
  unfold BeTime beTime; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure

/-! ### _run_once() (:1990-2074): the cancelled timers -/
/-- A timer that is cancelled is told so and left out of the new list. -/
def keepOne (l : List V) (h : V) : L (List V) := do let c ← flagL h "_cancelled"; if c = true then do let _ ← sets h "_scheduled" (.bool false); return l else return l ++ [h]
def KeepOne (l : List V) (h : V) (w : World) (s : S) (y : R (List V)) : Prop := Behind (FlagL h "_cancelled" w s) y fun c s => (c = true → Put h "_scheduled" (.bool false) w s y fun s => y = (.ok (l), s)) ∧ (¬c = true → y = (.ok (l ++ [h]), s))
theorem keepOne_iff {l h w s y} : KeepOne l h w s y ↔ Gives (keepOne l h) w s y := by
  unfold KeepOne keepOne; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)
/-- All timers are gone through, and those that are not cancelled make a new heap. -/
def sweepAll (o : V) : L Unit := do let q ← rd o "_scheduled"; let l ← forL q [] fun l h => (keepOne l h); let v ← lift (newOf l); let _ ← fn "heapq.heapify" [v] []; let _ ← sets o "_scheduled" v; let _ ← sets o "_timer_cancelled_count" (.int 0); return ()
def SweepAll (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_scheduled" w s y fun q s => For q [] (fun l h s z' => KeepOne l h w s z') w s y fun l s => NewOf l s y fun v s => On (w.ask "heapq.heapify" [v] s []) y fun _ s => Put o "_scheduled" v w s y fun s => Put o "_timer_cancelled_count" (.int 0) w s y fun s => y = (.ok (()), s)
theorem sweepAll_iff {o w s y} : SweepAll o w s y ↔ Gives (sweepAll o) w s y := by
  unfold SweepAll sweepAll; exact step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => keepOne_iff) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- One turn of the while: the first timer, when it is cancelled, is taken off. -/
def sweepHead (o : V) (_ : Unit) : L (Unit ⊕ Unit) := do let b ← flagL o "_scheduled"; if b = true then do let q ← rd o "_scheduled"; let h ← lift (itemAt q 0); let c ← flagL h "_cancelled"; if c = true then do let n ← rd o "_timer_cancelled_count"; let i ← lift (intL n); let _ ← sets o "_timer_cancelled_count" (.int (i - 1)); let q ← rd o "_scheduled"; let h ← fn "heapq.heappop" [q] []; let _ ← sets h "_scheduled" (.bool false); return .inl () else return .inr () else return .inr ()
def SweepHead (o : V) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ Unit)) : Prop := Behind (FlagL o "_scheduled" w s) y fun b s => (b = true → ReadP o "_scheduled" w s y fun q s => ItemAt q 0 w s y fun h s => Behind (FlagL h "_cancelled" w s) y fun c s => (c = true → ReadP o "_timer_cancelled_count" w s y fun n s => IntIs n s y fun i s => Put o "_timer_cancelled_count" (.int (i - 1)) w s y fun s => ReadP o "_scheduled" w s y fun q s => On (w.ask "heapq.heappop" [q] s []) y fun h s => Put h "_scheduled" (.bool false) w s y fun s => y = (.ok (.inl ()), s)) ∧ (¬c = true → y = (.ok (.inr ()), s))) ∧ (¬b = true → y = (.ok (.inr ()), s))
theorem sweepHead_iff {o w u s y} : SweepHead o w u s y ↔ Gives (sweepHead o u) w s y := by
  unfold SweepHead sweepHead; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
def sweepHeads (o : V) : L Unit := do let _ ← loop (sweepHead o) (); return ()
def SweepHeads (o : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (Runs (SweepHead o w) () s) y fun _ s => y = (.ok (()), s)
theorem sweepHeads_iff {o w s y} : SweepHeads o w s y ↔ Gives (sweepHeads o) w s y := by
  unfold SweepHeads sweepHeads; exact behind_iff (fun _ => gives_loop (At := SweepHead _ w) (step := sweepHead _) fun _ _ _ => sweepHead_iff) fun _ _ => gives_pure
/-- More than 100 timers, more than half of them cancelled: all are gone through; else only the head is looked at. -/
def sweep (o : V) : L Unit := do let q ← rd o "_scheduled"; let n ← lift (lenZ q); if 100 < n then do let c ← rd o "_timer_cancelled_count"; let i ← lift (intL c); let r ← lift (divM i n); let g ← lift (gtZ r halfV); let b ← lift (truthM g); if b = true then sweepAll o else sweepHeads o else sweepHeads o
def Sweep (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_scheduled" w s y fun q s => LenZ q w s y fun n s => (100 < n → ReadP o "_timer_cancelled_count" w s y fun c s => IntIs c s y fun i s => DivAt i n w s y fun r s => GtZ r halfV w s y fun g s => Truth g w s y fun b s => (b = true → SweepAll o w s y) ∧ (¬b = true → SweepHeads o w s y)) ∧ (¬(100 < n) → SweepHeads o w s y)
theorem sweep_iff {o w s y} : Sweep o w s y ↔ Gives (sweep o) w s y := by
  unfold Sweep sweep; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => step_iff (fun _ h => divM_iff h) fun _ _ => step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (sweepAll_iff) (sweepHeads_iff)) (sweepHeads_iff)

/-! ### The time to wait, the events and the timers that are over -/
/-- What is waited: at most a day, never a negative time. -/
def waitCut (t : V) : L V := do let c ← lift (gtZ t (.int 86400)); let b ← lift (truthM c); if b = true then return .int 86400 else do let c ← lift (ltZ t (.int 0)); let b ← lift (truthM c); if b = true then return .int 0 else return t
def WaitCut (t : V) (w : World) (s : S) (y : R V) : Prop := GtZ t (.int 86400) w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok (.int 86400), s)) ∧ (¬b = true → LtZ t (.int 0) w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok (.int 0), s)) ∧ (¬b = true → y = (.ok (t), s)))
theorem waitCut_iff {t w s y} : WaitCut t w s y ↔ Gives (waitCut t) w s y := by
  unfold WaitCut waitCut; exact step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure))
def waitTime (o : V) : L V := do let r ← flagL o "_ready"; if r = true then return .int 0 else do let p ← flagL o "_stopping"; if p = true then return .int 0 else do let b ← flagL o "_scheduled"; if b = true then do let q ← rd o "_scheduled"; let h ← lift (itemAt q 0); let u ← rd h "_when"; let n ← me o "time" [] []; let t ← lift (subM u n); waitCut t else return .none
def WaitTime (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_ready" w s) y fun r s => (r = true → y = (.ok (.int 0), s)) ∧ (¬r = true → Behind (FlagL o "_stopping" w s) y fun p s => (p = true → y = (.ok (.int 0), s)) ∧ (¬p = true → Behind (FlagL o "_scheduled" w s) y fun b s => (b = true → ReadP o "_scheduled" w s y fun q s => ItemAt q 0 w s y fun h s => ReadP h "_when" w s y fun u s => MethK o "time" [] [] w s y fun n s => SubAt u n w s y fun t s => WaitCut t w s y) ∧ (¬b = true → y = (.ok (.none), s))))
theorem waitTime_iff {o w s y} : WaitTime o w s y ↔ Gives (waitTime o) w s y := by
  unfold WaitTime waitTime; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => waitCut_iff) (gives_pure)))
/-- One turn of the while: a is self and end_time. -/
def dueOne (a : V × V) (_ : Unit) : L (Unit ⊕ Unit) := do let b ← flagL a.1 "_scheduled"; if b = true then do let q ← rd a.1 "_scheduled"; let h ← lift (itemAt q 0); let u ← rd h "_when"; let c ← lift (geM u a.2); let d ← lift (truthM c); if d = true then return .inr () else do let q ← rd a.1 "_scheduled"; let h ← fn "heapq.heappop" [q] []; let _ ← sets h "_scheduled" (.bool false); let r ← rd a.1 "_ready"; let _ ← me r "append" [h] []; return .inl () else return .inr ()
def DueOne (a : V × V) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ Unit)) : Prop := Behind (FlagL a.1 "_scheduled" w s) y fun b s => (b = true → ReadP a.1 "_scheduled" w s y fun q s => ItemAt q 0 w s y fun h s => ReadP h "_when" w s y fun u s => GeM u a.2 w s y fun c s => Truth c w s y fun d s => (d = true → y = (.ok (.inr ()), s)) ∧ (¬d = true → ReadP a.1 "_scheduled" w s y fun q s => On (w.ask "heapq.heappop" [q] s []) y fun h s => Put h "_scheduled" (.bool false) w s y fun s => ReadP a.1 "_ready" w s y fun r s => MethK r "append" [h] [] w s y fun _ s => y = (.ok (.inl ()), s))) ∧ (¬b = true → y = (.ok (.inr ()), s))
theorem dueOne_iff {a w u s y} : DueOne a w u s y ↔ Gives (dueOne a u) w s y := by
  unfold DueOne dueOne; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (gives_pure)

/-! ### The callbacks -/
/-- What is behind handle._run() in debug mode: t is t0. -/
def ranSlow (o h t : V) : L Unit := do let n ← me o "time" [] []; let d ← lift (subM n t); let l ← rd o "slow_callback_duration"; let c ← lift (geM d l); let b ← lift (truthM c); whenL b (do let u ← fn "_format_handle" [h] []; let _ ← fn "logger.warning" [st "Executing %s took %.3f seconds", u, d] []; return ())
def RanSlow (o h t : V) (w : World) (s : S) (y : R Unit) : Prop := MethK o "time" [] [] w s y fun n s => SubAt n t w s y fun d s => ReadP o "slow_callback_duration" w s y fun l s => GeM d l w s y fun c s => Truth c w s y fun b s => WhenL b (fun s z' => On (w.ask "_format_handle" [h] s []) z' fun u s => On (w.ask "logger.warning" [st "Executing %s took %.3f seconds", u, d] s []) z' fun _ s => z' = (.ok (()), s)) s y
theorem ranSlow_iff {o h t w s y} : RanSlow o h t w s y ↔ Gives (ranSlow o h t) w s y := by
  unfold RanSlow ranSlow; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- A callback in debug mode -/
def runTimed (o h : V) : L Unit := do match ← tryL (α := Unit) (do let _ ← sets o "_current_handle" h; let t ← me o "time" [] []; let _ ← me h "_run" [] []; ranSlow o h t) ["BaseException"] with | .inl e => (do let _ ← sets o "_current_handle" .none; fail e) | .inr _ => (do let _ ← sets o "_current_handle" .none; return ())
def RunTimed (o h : V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z' : R Unit => Put o "_current_handle" h w s z' fun s => MethK o "time" [] [] w s z' fun t s => MethK h "_run" [] [] w s z' fun _ s => RanSlow o h t w s z') ["BaseException"] y (fun e s => Put o "_current_handle" .none w s y fun s => y = (.error e, s)) (fun _ s => Put o "_current_handle" .none w s y fun s => y = (.ok (()), s))
theorem runTimed_iff {o h w s y} : RunTimed o h w s y ↔ Gives (runTimed o h) w s y := by
  unfold RunTimed runTimed; exact caught_iff (fun _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => ranSlow_iff) (fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- One turn of the for: the oldest handle is taken off, and run unless it is cancelled. -/
def runNext (o : V) : L Unit := do let q ← rd o "_ready"; let h ← me q "popleft" [] []; let c ← flagL h "_cancelled"; if c = true then return () else do let d ← flagL o "_debug"; if d = true then runTimed o h else do let _ ← me h "_run" [] []; return ()
def RunNext (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_ready" w s y fun q s => MethK q "popleft" [] [] w s y fun h s => Behind (FlagL h "_cancelled" w s) y fun c s => (c = true → y = (.ok (()), s)) ∧ (¬c = true → Behind (FlagL o "_debug" w s) y fun d s => (d = true → RunTimed o h w s y) ∧ (¬d = true → MethK h "_run" [] [] w s y fun _ s => y = (.ok (()), s)))
theorem runNext_iff {o w s y} : RunNext o w s y ↔ Gives (runNext o) w s y := by
  unfold RunNext runNext; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (runTimed_iff) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- _run_once() -/
def beOnce (o : V) : L V := do let _ ← sweep o; let t ← waitTime o; let p ← rd o "_selector"; let l ← me p "select" [t] []; let _ ← me o "_process_events" [l] []; let n ← me o "time" [] []; let r ← rd o "_clock_resolution"; let u ← fn "math.ulp" [n] []; let m ← maxOf r u; let e ← lift (plusM "+" n m); let _ ← loop (dueOne (o,e)) (); let q ← rd o "_ready"; let k ← lift (lenZ q); let _ ← loop (turnOf (runNext o)) k.toNat; return .none
def BeOnce (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (Sweep o w s) y fun _ s => Behind (WaitTime o w s) y fun t s => ReadP o "_selector" w s y fun p s => MethK p "select" [t] [] w s y fun l s => MethK o "_process_events" [l] [] w s y fun _ s => MethK o "time" [] [] w s y fun n s => ReadP o "_clock_resolution" w s y fun r s => On (w.ask "math.ulp" [n] s []) y fun u s => Behind (MaxOf r u w s) y fun m s => PlusAt "+" n m w s y fun e s => Behind (Runs (DueOne (o,e) w) () s) y fun _ s => ReadP o "_ready" w s y fun q s => LenZ q w s y fun k s => Behind (Runs (TurnOf (RunNext o w) w) k.toNat s) y fun _ s => y = (.ok (.none), s)
theorem beOnce_iff {o w s y} : BeOnce o w s y ↔ Gives (beOnce o) w s y := by
  unfold BeOnce beOnce; exact behind_iff (fun _ => sweep_iff) fun _ _ => behind_iff (fun _ => waitTime_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => maxOf_iff) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := DueOne _ w) (step := dueOne _) fun _ _ _ => dueOne_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := TurnOf _ w) (step := turnOf _) fun _ _ _ => turnOf_iff fun _ _ => runNext_iff) fun _ _ => gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

