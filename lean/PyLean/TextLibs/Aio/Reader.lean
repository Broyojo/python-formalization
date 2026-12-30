import PyLean.TextLibs.Aio.Handle

/-! Lib/asyncio/streams.py:423-790, CPython 3.15.2: StreamReader, with its laws. self is a StreamReader whose attributes are a part of the state; its methods are run, not asked. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The attributes of self -/
def noFieldX (n : String) : X := builtinX "AttributeError" [] (cs ("'StreamReader' object has no attribute '" ++ n ++ "'"))
/-- `self.n` -/
def fR (n : String) : M V := heldM ("self." ++ n) (noFieldX n)
def FR {β : Type} (n : String) (s : S) (y : R β) (K : V → S → Prop) : Prop := Held s ("self." ++ n) (builtinX "AttributeError" [] (cs ("'StreamReader' object has no attribute '" ++ n ++ "'"))) y fun v => K v s
theorem fR_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FR n s y K ↔ y = Then (fR n w s) k := held_iff fun _ => h _ _
def fNow (n : String) (v : V) (s : S) : S := s.put [(cs ("self." ++ n), v)]
/-- `self.n = v` -/
def fP (n : String) (v : V) : M V := fun _ s => (.ok .none, fNow n v s)
def FP (n : String) (v : V) (s : S) (K : S → Prop) : Prop := K (fNow n v s)
theorem fP_iff {β : Type} {n v} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : FP n v s K ↔ y = Then (fP n v w s) k := h .none _
/-- A bytearray with the bytes t -/
abbrev barr (t : T) : V := .dict (V.list [.meth (cs "bytearray"), .str t])
/-- What is in self._buffer -/
def bufM : M T := do let v ← fR "_buffer"; match rawIn v with | some t => return t | none => raise badShape
def BufAt {β : Type} (s : S) (y : R β) (K : T → S → Prop) : Prop := FR "_buffer" s y fun v s => (∀ t, rawIn v = some t → K t s) ∧ (rawIn v = none → y = (.error badShape, s))
theorem bufM_iff {β : Type} {w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : BufAt s y K ↔ y = Then (bufM w s) k := by
  unfold BufAt bufM; rw [bind_run, then_then]; refine fR_iff fun v s => ?_; cases rawIn v with
  | none => exact ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
  | some t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ (h _ _)
/-- `self._buffer.take_bytes(n)`: the first n bytes, which are no longer in the buffer -/
def takeM (n : Nat) : M T := do let b ← bufM; if n ≤ b.length then do let _ ← fP "_buffer" (barr (b.drop n)); return b.take n else raise (builtinX "IndexError" ["LookupError"] (cs "can't take " ++ (Bd.num n ++ (cs " bytes outside size " ++ Bd.num b.length))))
def TakeAt {β : Type} (n : Nat) (s : S) (y : R β) (K : T → S → Prop) : Prop := BufAt s y fun b s => (∀ a c, b = a ++ c → a.length = n → FP "_buffer" (barr c) s fun s => K a s) ∧
  (b.length < n → y = (.error (builtinX "IndexError" ["LookupError"] (cs "can't take " ++ (Bd.num n ++ (cs " bytes outside size " ++ Bd.num b.length)))), s))
theorem takeM_iff {β : Type} {n w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TakeAt n s y K ↔ y = Then (takeM n w s) k := by
  unfold TakeAt takeM; rw [bind_run, then_then]; refine bufM_iff fun b s => ?_; rw [ite_run, then_ite]
  by_cases g : n ≤ b.length
  · rw [if_pos g]; refine Iff.trans ⟨fun q => q.1 (b.take n) (b.drop n) (List.take_append_drop n b).symm (by simp [g]), fun q => ⟨fun a c e l => ?_, fun l => by omega⟩⟩ (h _ _)
    subst e; subst l; rw [List.take_left, List.drop_left] at q; exact q
  · rw [if_neg g]; exact ⟨fun q => q.2 (by omega), fun q => ⟨fun a c e l => absurd (by subst e; rw [List.length_append]; omega) g, fun _ => q⟩⟩
/-- `raise v` -/
def raiseE {α : Type} (v : V) : L α := match asX v with | some e => fail e | none => fail (typeX (cs "exceptions must derive from BaseException"))
def RaiseE {α : Type} (v : V) (s : S) (y : R α) : Prop := (∀ e, asX v = some e → y = (.error e, s)) ∧ (asX v = none → y = (.error (builtinX "TypeError" [] (cs "exceptions must derive from BaseException")), s))
theorem raiseE_iff {α : Type} {v} {w : World} {s} {y : R α} : RaiseE v s y ↔ Gives (raiseE v) w s y := by
  unfold RaiseE raiseE; cases asX v with
  | some e => exact Iff.trans ⟨fun g => g.1 e rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ gives_raise
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ gives_raise
/-- `2 * v` for the limit v, a number or an object -/
def twiceV (v : V) : Except X V := match kdOf v with | .num i => .ok (.int (2 * i)) | .flt x => .ok (fltV (Binary64.F64.mul (Binary64.F64.ofInt 2) x)) | _ => .error badShape
def twiceM (v : V) : M V := if isObj v = true then call "*" [.int 2, v] else fun _ s => (twiceV v, s)
def Twice {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "*" [.int 2, v] s) y K) ∧ (¬isObj v = true → (∀ i, kdOf v = .num i → K (.int (2 * i)) s) ∧ (∀ x, kdOf v = .flt x → K (fltV (Binary64.F64.mul (Binary64.F64.ofInt 2) x)) s) ∧
  ((∀ i, kdOf v ≠ .num i) → (∀ x, kdOf v ≠ .flt x) → y = (.error badShape, s)))
theorem twice_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Twice v w s y K ↔ y = Then (twiceM v w s) k := by
  unfold Twice twiceM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  show _ ↔ y = Then (twiceV v, s) k; unfold twiceV; cases kdOf v with
  | num i => exact Iff.trans ⟨fun g => g.1 i rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => (by cases e), fun n => absurd rfl (n i)⟩⟩ (h _ _)
  | flt x => exact Iff.trans ⟨fun g => g.2.1 x rfl, fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e; exact g), fun _ n => absurd rfl (n x)⟩⟩ (h _ _)
  | _ => exact ⟨fun g => g.2.2 (fun _ e => by cases e) (fun _ e => by cases e), fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ => g⟩⟩
macro "rk" : tactic => `(tactic| repeat' first
  | with_reducible refine step_iff (fun _ h => fR_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fP_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => bufM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => takeM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => twice_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => loM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fmtA_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => ltZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => gtZ_iff h) fun _ _ => ?_
  | with_reducible exact last_iff (fR_iff fun _ _ => Iff.rfl)
  | with_reducible exact raiseE_iff
  | cp1
  | exact gives_raise)

/-! ### Coroutines -/
/-- p run by an `await`: a StopIteration that leaves it becomes a RuntimeError. -/
def coro {α : Type} (p : L α) : L α := do match ← tryL p ["StopIteration"] with | .inl _ => fail (builtinX "RuntimeError" [] (cs "coroutine raised StopIteration")) | .inr v => return v
def Coro {α : Type} (A : R α → Prop) (y : R α) : Prop := Caught A ["StopIteration"] y (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "coroutine raised StopIteration")), s)) fun v s => y = (.ok v, s)
theorem coro_iff {α : Type} {A} {p : L α} {w s y} (h : ∀ r, A r ↔ Gives p w s r) : Coro A y ↔ Gives (coro p) w s y := by unfold Coro coro; exact caught_iff h (fun _ _ => gives_raise) fun _ _ => gives_pure
/-- The call of the `async def` n with the body p and what its await gives; without the await (a.2 is false) there is only a coroutine. -/
def coF {α β : Type} (n : String) (g : V → β) (p : α → L β) (a : α × Bool) : L β := if a.2 = true then coro (p a.1) else return g (coroOf n)
def CoAt {α β : Type} (n : String) (g : V → β) (At : α → World → S → R β → Prop) (a : α × Bool) (w : World) (s : S) (y : R β) : Prop := (a.2 = true → Coro (At a.1 w s) y) ∧ (¬a.2 = true → y = (.ok (g (.meth (cs ("coroutine " ++ n)))), s))
theorem coF_iff {α β : Type} {n} {g : V → β} {At : α → World → S → R β → Prop} {p : α → L β} (h : ∀ {a w s y}, At a w s y ↔ Gives (p a) w s y) {a w s y} : CoAt n g At a w s y ↔ Gives (coF n g p a) w s y := gives_if (coro_iff fun _ => h) gives_pure
/-- What readuntil(), read() and readexactly() end with: a value, an IncompleteReadError with its text, partial and expected, or a LimitOverrunError with its text and consumed. Another exception is that of the run. -/
inductive Out | val (v : V) | short (t : T) (partial_ : T) (expected : V) | over (t : T) (consumed : Nat)
  deriving DecidableEq

/-! ### __init__ and __repr__ (:427-465) -/
structure ReaderArgs where
  limit : Option V
  loop : Option V
/-- What is behind self._loop -/
def readerRest : L V := do
  let _ ← lift (fP "_buffer" (barr [])); let _ ← lift (fP "_eof" (.bool false)); let _ ← lift (fP "_waiter" .none); let _ ← lift (fP "_exception" .none); let _ ← lift (fP "_transport" .none); let _ ← lift (fP "_paused" (.bool false))
  let l ← lift (fR "_loop"); let d ← me l "get_debug"
  if (← is d) = true then do let f ← fn "sys._getframe" [.int 1]; let t ← fn "format_helpers.extract_stack" [f]; let _ ← lift (fP "_source_traceback" t); return .none else return .none
def ReaderRest (w : World) (s : S) (y : R V) : Prop := FP "_buffer" (.dict (V.list [.meth (cs "bytearray"), .str []])) s fun s => FP "_eof" (.bool false) s fun s => FP "_waiter" .none s fun s => FP "_exception" .none s fun s => FP "_transport" .none s fun s => FP "_paused" (.bool false) s fun s =>
  FR "_loop" s y fun l s => MethK l "get_debug" [] [] w s y fun d s => Truth d w s y fun b s => (b = true → On (w.ask "sys._getframe" [.int 1] s) y fun f s => On (w.ask "format_helpers.extract_stack" [f] s) y fun t s => FP "_source_traceback" t s fun s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem readerRest_iff {w s y} : ReaderRest w s y ↔ Gives readerRest w s y := by unfold ReaderRest readerRest; rk
def readerInit (a : ReaderArgs) : L V := do
  let c ← lift (loM (dflt a.limit (.int 65536)) (.int 0))
  if (← is c) = true then fail (builtinX "ValueError" [] (cs "Limit cannot be <= 0")) else do
    let _ ← lift (fP "_limit" (dflt a.limit (.int 65536)))
    if dflt a.loop .none = .none then do let l ← fn "events.get_event_loop"; let _ ← lift (fP "_loop" l); readerRest else do let _ ← lift (fP "_loop" (dflt a.loop .none)); readerRest
def ReaderInitAt (a : ReaderArgs) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.limit (.int 65536) m → ∀ l, Arg a.loop .none l → LoM m (.int 0) w s y fun c s => Truth c w s y fun b s => (b = true → y = (.error (builtinX "ValueError" [] (cs "Limit cannot be <= 0")), s)) ∧
  (¬b = true → FP "_limit" m s fun s => (l = .none → On (w.ask "events.get_event_loop" [] s) y fun l s => FP "_loop" l s fun s => ReaderRest w s y) ∧ (¬l = .none → FP "_loop" l s fun s => ReaderRest w s y))
theorem readerInit_iff {a w s y} : ReaderInitAt a w s y ↔ Gives (readerInit a) w s y := by unfold ReaderInitAt readerInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; rk <;> exact readerRest_iff
/-- `v != _DEFAULT_LIMIT` -/
def notDefault (v : V) : M V := if isObj v = true then call "!=" [v, .int 65536] else return .bool (!sameVal v (.int 65536))
def NotDefault {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "!=" [v, .int 65536] s) y K) ∧ (¬isObj v = true → (SameVal v (.int 65536) → K (.bool false) s) ∧ (¬SameVal v (.int 65536) → K (.bool true) s))
theorem notDefault_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NotDefault v w s y K ↔ y = Then (notDefault v w s) k := by
  unfold NotDefault notDefault; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  rw [sameVal_iff, pure_run, then_ok]; cases sameVal v (.int 65536) with
  | true => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩ (h _ _)
  | false => exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun n => (by cases n), fun _ => g⟩⟩ (h _ _)
/-- `repr(v)`; that of an exception is asked of the outside too. -/
def repE (v : V) : M T := if (asX v).isSome = true then do let r ← call "repr" [v]; (match r with | .str t => return t | _ => raise badShape) else repA v
def RepE {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ((asX v).isSome = true → On (w.ask "repr" [v] s) y fun r s => (∀ t, r = .str t → K t s) ∧ ((∀ t, r ≠ .str t) → y = (.error badShape, s))) ∧ (¬(asX v).isSome = true → RepW w y .whole v s K)
theorem repE_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : RepE v w s y K ↔ y = Then (repE v w s) k := by
  unfold RepE repE; rw [ite_run, then_ite]; refine if_iff ?_ (repW_iff h); rw [bind_run, then_then]; refine on_iff fun r s => ?_
  cases r with
  | str t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => absurd rfl (n t)⟩⟩ (h _ _)
  | _ => exact ⟨fun g => g.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
/-- `if self.n: info.append(f'm={self.n!r}')` -/
def partR (n m : String) (l : List T) : L (List T) := do if (← is (← lift (fR n))) = true then do let v ← lift (fR n); let t ← lift (repE v); return l ++ [cs m ++ (cs "=" ++ t)] else return l
def PartR (n m : String) (l : List T) (w : World) (s : S) (y : R (List T)) : Prop := FR n s y fun v s => Truth v w s y fun b s => (b = true → FR n s y fun v s => RepE v w s y fun t s => y = (.ok (l ++ [cs m ++ (cs "=" ++ t)]), s)) ∧ (¬b = true → y = (.ok l, s))
theorem partR_iff {n m l w s y} : PartR n m l w s y ↔ Gives (partR n m l) w s y := by unfold PartR partR; rk; exact step_iff (fun _ h => repE_iff h) fun _ _ => gives_pure
/-- `if self.n: info.append(m)` -/
def partF (n m : String) (l : List T) : L (List T) := do if (← is (← lift (fR n))) = true then return l ++ [cs m] else return l
def PartF (n m : String) (l : List T) (w : World) (s : S) (y : R (List T)) : Prop := FR n s y fun v s => Truth v w s y fun b s => (b = true → y = (.ok (l ++ [cs m]), s)) ∧ (¬b = true → y = (.ok l, s))
theorem partF_iff {n m l w s y} : PartF n m l w s y ↔ Gives (partF n m l) w s y := by unfold PartF partF; rk
def partL (l : List T) : L (List T) := do let v ← lift (fR "_limit"); let c ← lift (notDefault v); if (← is c) = true then do let v ← lift (fR "_limit"); let t ← lift (fmtA v); return l ++ [cs "limit=" ++ t] else return l
def PartL (l : List T) (w : World) (s : S) (y : R (List T)) : Prop := FR "_limit" s y fun v s => NotDefault v w s y fun c s => Truth c w s y fun b s => (b = true → FR "_limit" s y fun v s => FmtA v w s y fun t s => y = (.ok (l ++ [cs "limit=" ++ t]), s)) ∧ (¬b = true → y = (.ok l, s))
theorem partL_iff {l w s y} : PartL l w s y ↔ Gives (partL l) w s y := by unfold PartL partL; refine step_iff (fun _ h => fR_iff h) fun _ _ => step_iff (fun _ h => notDefault_iff h) fun _ _ => ?_; rk
def readerRepr (_ : Unit) : L V := do
  let b ← lift bufM
  let l ← partF "_eof" "eof" (if b = [] then [cs "StreamReader"] else [cs "StreamReader", Bd.num b.length ++ cs " bytes"])
  let l ← partL l; let l ← partR "_waiter" "waiter" l; let l ← partR "_exception" "exception" l; let l ← partR "_transport" "transport" l; let l ← partF "_paused" "paused" l
  return .str (cs "<" ++ (spaced l ++ cs ">"))
def ReaderReprAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := BufAt s y fun b s => ∀ h, (b = [] → h = [cs "StreamReader"]) → (b ≠ [] → h = [cs "StreamReader", Bd.num b.length ++ cs " bytes"]) → Behind (PartF "_eof" "eof" h w s) y fun l s => Behind (PartL l w s) y fun l s =>
  Behind (PartR "_waiter" "waiter" l w s) y fun l s => Behind (PartR "_exception" "exception" l w s) y fun l s => Behind (PartR "_transport" "transport" l w s) y fun l s => Behind (PartF "_paused" "paused" l w s) y fun l s => y = (.ok (.str (cs "<" ++ ((l.intersperse (cs " ")).flatten ++ cs ">"))), s)
theorem readerRepr_iff {a w s y} : ReaderReprAt a w s y ↔ Gives (readerRepr a) w s y := by
  unfold ReaderReprAt readerRepr; refine step_iff (fun _ h => bufM_iff h) fun b s => ?_
  refine Iff.trans ⟨fun g => g (if b = [] then [cs "StreamReader"] else [cs "StreamReader", Bd.num b.length ++ cs " bytes"]) (fun e => if_pos e) (fun e => if_neg e), fun g h h1 h2 => ?_⟩
    (behind_iff (fun _ => partF_iff) fun _ _ => behind_iff (fun _ => partL_iff) fun _ _ => behind_iff (fun _ => partR_iff) fun _ _ => behind_iff (fun _ => partR_iff) fun _ _ => behind_iff (fun _ => partR_iff) fun _ _ => behind_iff (fun _ => partF_iff) fun _ _ => gives_pure)
  by_cases e : b = []
  · rw [h1 e]; rw [if_pos e] at g; exact g
  · rw [h2 e]; rw [if_neg e] at g; exact g

/-! ### The short methods (:467-528) -/
def readerExc (_ : Unit) : L V := do let v ← lift (fR "_exception"); return v
def ReaderExcAt (_ : Unit) (_ : World) (s : S) (y : R V) : Prop := FR "_exception" s y fun v s => y = (.ok v, s)
theorem readerExc_iff {a w s y} : ReaderExcAt a w s y ↔ Gives (readerExc a) w s y := by unfold ReaderExcAt readerExc; rk
/-- The waiter is taken from self and told, with the method n, unless it is cancelled. -/
def tellWaiter (n : String) (v : V) : L V := do
  let f ← lift (fR "_waiter")
  if f = .none then return .none else do let _ ← lift (fP "_waiter" .none); if (← is (← me f "cancelled")) = true then return .none else do let _ ← me f n [v]; return .none
def TellWaiter (n : String) (v : V) (w : World) (s : S) (y : R V) : Prop := FR "_waiter" s y fun f s => (f = .none → y = (.ok .none, s)) ∧
  (¬f = .none → FP "_waiter" .none s fun s => MethK f "cancelled" [] [] w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → MethK f n [v] [] w s y fun _ s => y = (.ok .none, s)))
theorem tellWaiter_iff {n v w s y} : TellWaiter n v w s y ↔ Gives (tellWaiter n v) w s y := by unfold TellWaiter tellWaiter; rk
def setExc (e : V) : L V := do let _ ← lift (fP "_exception" e); tellWaiter "set_exception" e
def SetExcAt (e : V) (w : World) (s : S) (y : R V) : Prop := FP "_exception" e s fun s => TellWaiter "set_exception" e w s y
theorem setExc_iff {e w s y} : SetExcAt e w s y ↔ Gives (setExc e) w s y := by unfold SetExcAt setExc; rk; exact tellWaiter_iff
def wakeUp (_ : Unit) : L V := tellWaiter "set_result" .none
def WakeUpAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := TellWaiter "set_result" .none w s y
theorem wakeUp_iff {a w s y} : WakeUpAt a w s y ↔ Gives (wakeUp a) w s y := tellWaiter_iff
def assertX (t : String) : X := builtinX "AssertionError" [] (cs t)
def setTrans (t : V) : L V := do if (← lift (fR "_transport")) = .none then do let _ ← lift (fP "_transport" t); return .none else fail (assertX "Transport already set")
def SetTransAt (t : V) (_ : World) (s : S) (y : R V) : Prop := FR "_transport" s y fun v s => (v = .none → FP "_transport" t s fun s => y = (.ok .none, s)) ∧ (¬v = .none → y = (.error (builtinX "AssertionError" [] (cs "Transport already set")), s))
theorem setTrans_iff {t w s y} : SetTransAt t w s y ↔ Gives (setTrans t) w s y := by unfold SetTransAt setTrans; rk
def newTrans (t : V) : L V := do if (← lift (fR "_transport")) = .none then fail (assertX "Transport not set") else do let _ ← lift (fP "_transport" t); return .none
def NewTransAt (t : V) (_ : World) (s : S) (y : R V) : Prop := FR "_transport" s y fun v s => (v = .none → y = (.error (builtinX "AssertionError" [] (cs "Transport not set")), s)) ∧ (¬v = .none → FP "_transport" t s fun s => y = (.ok .none, s))
theorem newTrans_iff {t w s y} : NewTransAt t w s y ↔ Gives (newTrans t) w s y := by unfold NewTransAt newTrans; rk
/-- h is the handled exception. -/
def mayResume (h : Names) : L V := do
  if (← is (← lift (fR "_paused"))) = true then do
    let b ← lift bufM; let l ← lift (fR "_limit")
    if (← is (← lift (loM (.int b.length) l))) = true then do let _ ← lift (fP "_paused" (.bool false)); let t ← lift (fR "_transport"); let _ ← me t "resume_reading" [] h; return .none else return .none
  else return .none
def MayResumeAt (h : Names) (w : World) (s : S) (y : R V) : Prop := FR "_paused" s y fun p s => Truth p w s y fun p s => (p = true → BufAt s y fun b s => FR "_limit" s y fun l s => LoM (.int b.length) l w s y fun c s => Truth c w s y fun c s =>
  (c = true → FP "_paused" (.bool false) s fun s => FR "_transport" s y fun t s => MethK t "resume_reading" [] h w s y fun _ s => y = (.ok .none, s)) ∧ (¬c = true → y = (.ok .none, s))) ∧ (¬p = true → y = (.ok .none, s))
theorem mayResume_iff {h w s y} : MayResumeAt h w s y ↔ Gives (mayResume h) w s y := by unfold MayResumeAt mayResume; rk
def feedEof (_ : Unit) : L V := do let _ ← lift (fP "_eof" (.bool true)); tellWaiter "set_result" .none
def FeedEofAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := FP "_eof" (.bool true) s fun s => TellWaiter "set_result" .none w s y
theorem feedEof_iff {a w s y} : FeedEofAt a w s y ↔ Gives (feedEof a) w s y := by unfold FeedEofAt feedEof; rk; exact tellWaiter_iff
def atEof (_ : Unit) : L V := do let e ← lift (fR "_eof"); if (← is e) = true then do let b ← lift bufM; return .bool (decide (b = [])) else return e
def AtEofAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := FR "_eof" s y fun e s => Truth e w s y fun c s => (c = true → BufAt s y fun b s => y = (.ok (.bool (decide (b = []))), s)) ∧ (¬c = true → y = (.ok e, s))
theorem atEof_iff {a w s y} : AtEofAt a w s y ↔ Gives (atEof a) w s y := by unfold AtEofAt atEof; rk
/-- The buffer is as it was when it was read: what an object was asked for in between has left it alone. -/
def stillM (b : T) : M V := fun _ s => (if (s.attrs (cs "self._buffer")).bind rawIn = some b then .ok .none else .error badShape, s)
def Still {β : Type} (b : T) (s : S) (y : R β) (K : S → Prop) : Prop := (∀ v, s.attrs (cs "self._buffer") = some v → rawIn v = some b → K s) ∧ ((∀ v, s.attrs (cs "self._buffer") = some v → rawIn v ≠ some b) → y = (.error badShape, s))
theorem stillM_iff {β : Type} {b} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : Still b s y K ↔ y = Then (stillM b w s) k := by
  unfold Still stillM; cases e : s.attrs (cs "self._buffer") with
  | none => exact ⟨fun g => g.2 fun _ q => (by cases q), fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩
  | some v =>
    simp only [Option.bind_some]; by_cases q : rawIn v = some b
    · rw [if_pos q]; exact Iff.trans ⟨fun g => g.1 v rfl q, fun g => ⟨fun _ _ _ => g, fun n => absurd q (n v rfl)⟩⟩ (h _ _)
    · rw [if_neg q]; exact ⟨fun g => g.2 fun _ e => (by cases e; exact q), fun g => ⟨fun _ e r => (by cases e; exact absurd r q), fun _ => g⟩⟩
/-- The number that v is, or that the __index__() of the object v gives -/
def indexO (v : V) : M Int := if isObj v = true then do let r ← call "__index__" [v]; (match numOf r with | some i => return i | none => raise badShape) else match numOf v with
  | some i => return i
  | none => raise (typeX (cs "'" ++ (kindName v ++ cs "' object cannot be interpreted as an integer")))
def IndexO {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (isObj v = true → On (w.ask "__index__" [v] s) y fun r s => (∀ i, numOf r = some i → K i s) ∧ (numOf r = none → y = (.error badShape, s))) ∧
  (¬isObj v = true → (∀ i, numOf v = some i → K i s) ∧ (numOf v = none → y = (.error (builtinX "TypeError" [] (cs "'" ++ (kindName v ++ cs "' object cannot be interpreted as an integer"))), s)))
theorem indexO_iff {β : Type} {v w s} {y : R β} {K} {k : Int → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IndexO v w s y K ↔ y = Then (indexO v w s) k := by
  unfold IndexO indexO; rw [ite_run, then_ite]; refine if_iff ?_ ?_
  · rw [bind_run, then_then]; refine on_iff fun r s => ?_; rw [opt_two]; cases numOf r with | some i => exact h _ _ | none => exact Iff.rfl
  · rw [opt_two]; cases numOf v with | some i => exact h _ _ | none => exact Iff.rfl
/-- A member as a byte (Objects/bytearrayobject.c:25-45) -/
def byteM (v : V) : M Nat := do let i ← indexO v; if 0 ≤ i ∧ i < 256 then return i.toNat else raise (builtinX "ValueError" [] (cs "byte must be in range(0, 256)"))
def ByteAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Nat → S → Prop) : Prop := IndexO v w s y fun i s => (∀ n : Nat, i = n → n < 256 → K n s) ∧ (i < 0 ∨ 256 ≤ i → y = (.error (builtinX "ValueError" [] (cs "byte must be in range(0, 256)")), s))
theorem byteM_iff {β : Type} {v w s} {y : R β} {K} {k : Nat → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ByteAt v w s y K ↔ y = Then (byteM v w s) k := by
  unfold ByteAt byteM; rw [bind_run, then_then]; refine indexO_iff fun i s => ?_; rw [ite_run, then_ite]
  by_cases p : 0 ≤ i ∧ i < 256
  · rw [if_pos p]; exact Iff.trans ⟨fun g => g.1 i.toNat (by omega) (by omega), fun g => ⟨fun n e _ => (by subst e; exact g), fun q => by omega⟩⟩ (h _ _)
  · rw [if_neg p]; exact ⟨fun g => g.2 (by omega), fun g => ⟨fun n e l => absurd (by omega) p, fun _ => g⟩⟩
/-- What feed_data() gets; name: the name of the type of an object; buf: whether the type of data, an object, has a buffer -/
structure FeedArgs where
  data : V
  name : V → T := fun _ => cs "object"
  buf : Bool := false
/-- The name of the type of a value -/
def FeedArgs.of (a : FeedArgs) (v : V) : T := typeBy a.name v
def isStr : V → Bool | .str _ => true | _ => false
/-- The bytes that data has: a buffer, or the members of an iterable, one after the other; b is what the buffer of self has. -/
def moreL (a : FeedArgs) : L T := do
  if isObj a.data = true ∧ a.buf = true then do
    let r ← lift (tryX (call "buffer" [a.data]) ["BaseException"] fun _ => raise (typeX (cs "can't set bytearray slice from " ++ cut100 (a.name a.data))))
    match rawIn r with | some t => return t | none => fail badShape
  else if isStr a.data = true then fail (typeX (cs "expected iterable of integers; got: 'str'"))
  else do
    match ← tryL (lift (srcM a.data)) ["TypeError"] with
    | .inl _ => fail (typeX (cs "can't extend bytearray with " ++ cut100 (a.of a.data)))
    | .inr q => loop (forTurn fun l x => do let i ← lift (byteM x); return l ++ [i]) (q, [])
def MoreAt (a : FeedArgs) (w : World) (s : S) (y : R T) : Prop :=
  (isObj a.data = true ∧ a.buf = true → Attempt (fun r => On (w.ask "buffer" [a.data] s) r fun b s => r = (.ok b, s)) ["BaseException"] y (fun _ s => y = (.error (builtinX "TypeError" [] (cs "can't set bytearray slice from " ++ cut100 (a.name a.data))), s)) fun b s =>
    (∀ t, rawIn b = some t → y = (.ok t, s)) ∧ (rawIn b = none → y = (.error badShape, s))) ∧
  (¬(isObj a.data = true ∧ a.buf = true) → (isStr a.data = true → y = (.error (builtinX "TypeError" [] (cs "expected iterable of integers; got: 'str'")), s)) ∧ (¬isStr a.data = true →
    Caught (fun r : R Src => Source a.data w s r fun q s => r = (.ok q, s)) ["TypeError"] y (fun _ s => y = (.error (builtinX "TypeError" [] (cs "can't extend bytearray with " ++ cut100 (typeBy a.name a.data))), s)) fun q s =>
      Runs (ForTurn (fun l x s r => ByteAt x w s r fun i s => r = (.ok (l ++ [i]), s)) w) (q, []) s y))
theorem moreL_iff {a w s y} : MoreAt a w s y ↔ Gives (moreL a) w s y := by
  unfold MoreAt moreL; refine gives_if ?_ (gives_if gives_raise ?_)
  · refine step_iff (P := Attempt _ _ y _ _) (K := fun b s => (∀ t, rawIn b = some t → y = (.ok t, s)) ∧ (rawIn b = none → y = (.error badShape, s))) (fun k h => ?_) fun b s => ?_
    · rw [try_run, then_else]
      exact attempt_iff (fun r => (on_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure]; rfl)) (fun _ _ => Iff.rfl) h
    · rw [opt_two]; cases rawIn b with | some t => exact gives_pure | none => exact gives_raise
  · refine caught_iff (fun _ => last_iff (source_iff fun _ _ => Iff.rfl)) (fun _ _ => gives_raise) fun q s => ?_
    dsimp only; exact gives_loop (forTurn_iff (b := fun l x => do let i ← lift (byteM x); return l ++ [i]) fun l x s r => step_iff (fun _ h => byteM_iff h) fun _ _ => gives_pure)
/-- `self._buffer.extend(data)` for a data that is true (Objects/bytearrayobject.c:2246-2343): the buffer is read first, and gets its new bytes when data has given all of them. -/
def extendL (a : FeedArgs) : L V := do
  let b ← lift bufM
  match rawIn a.data with
  | some t => do let _ ← lift (fP "_buffer" (barr (b ++ t))); return .none
  | none => do let t ← moreL a; let _ ← lift (stillM b); let _ ← lift (fP "_buffer" (barr (b ++ t))); return .none
def ExtendAt (a : FeedArgs) (w : World) (s : S) (y : R V) : Prop := BufAt s y fun b s => (∀ t, rawIn a.data = some t → FP "_buffer" (.dict (V.list [.meth (cs "bytearray"), .str (b ++ t)])) s fun s => y = (.ok .none, s)) ∧
  (rawIn a.data = none → Behind (MoreAt a w s) y fun t s => Still b s y fun s => FP "_buffer" (.dict (V.list [.meth (cs "bytearray"), .str (b ++ t)])) s fun s => y = (.ok .none, s))
theorem extendL_iff {a w s y} : ExtendAt a w s y ↔ Gives (extendL a) w s y := by
  unfold ExtendAt extendL; refine step_iff (fun _ h => bufM_iff h) fun b s => ?_; rw [opt_two]; cases rawIn a.data with
  | some t => exact step_iff (fun _ h => fP_iff h) fun _ _ => gives_pure
  | none => exact behind_iff (fun _ => moreL_iff) fun _ _ => step_iff (fun _ h => stillM_iff h) fun _ _ => step_iff (fun _ h => fP_iff h) fun _ _ => gives_pure
/-- What is behind the test: the transport is stopped, or forgotten when it cannot. -/
def stopTrans : L V := do
  match ← tryL (do let t ← lift (fR "_transport"); let _ ← me t "pause_reading"; return V.none) ["NotImplementedError"] with
  | .inl _ => do let _ ← lift (fP "_transport" .none); return .none
  | .inr _ => do let _ ← lift (fP "_paused" (.bool true)); return .none
def StopTrans (w : World) (s : S) (y : R V) : Prop := Caught (fun r : R V => FR "_transport" s r fun t s => MethK t "pause_reading" [] [] w s r fun _ s => r = (.ok .none, s)) ["NotImplementedError"] y (fun _ s => FP "_transport" .none s fun s => y = (.ok .none, s)) fun _ s => FP "_paused" (.bool true) s fun s => y = (.ok .none, s)
theorem stopTrans_iff {w s y} : StopTrans w s y ↔ Gives stopTrans w s y := by unfold StopTrans stopTrans; exact caught_iff (fun _ => by rk) (fun _ _ => by rk) fun _ _ => by rk
def feedData (a : FeedArgs) : L V := do
  if (← is (← lift (fR "_eof"))) = true then fail (assertX "feed_data after feed_eof") else do
    if (← is a.data) = true then do
      let _ ← extendL a; let _ ← tellWaiter "set_result" .none
      if (← lift (fR "_transport")) = .none then return .none else do
        if (← is (← lift (fR "_paused"))) = true then return .none else do
          let b ← lift bufM; let l ← lift (fR "_limit"); let m ← lift (twiceM l)
          if (← is (← lift (gtZ (.int b.length) m))) = true then stopTrans else return .none
    else return .none
def FeedDataAt (a : FeedArgs) (w : World) (s : S) (y : R V) : Prop := FR "_eof" s y fun e s => Truth e w s y fun e s => (e = true → y = (.error (builtinX "AssertionError" [] (cs "feed_data after feed_eof")), s)) ∧ (¬e = true → Truth a.data w s y fun c s => (c = true →
  Behind (ExtendAt a w s) y fun _ s => Behind (TellWaiter "set_result" .none w s) y fun _ s => FR "_transport" s y fun t s => (t = .none → y = (.ok .none, s)) ∧ (¬t = .none → FR "_paused" s y fun p s => Truth p w s y fun p s => (p = true → y = (.ok .none, s)) ∧
    (¬p = true → BufAt s y fun b s => FR "_limit" s y fun l s => Twice l w s y fun m s => GtZ (.int b.length) m w s y fun g s => Truth g w s y fun g s => (g = true → StopTrans w s y) ∧ (¬g = true → y = (.ok .none, s))))) ∧ (¬c = true → y = (.ok .none, s)))
theorem feedData_iff {a w s y} : FeedDataAt a w s y ↔ Gives (feedData a) w s y := by
  unfold FeedDataAt feedData; rk; refine behind_iff (fun _ => extendL_iff) fun _ _ => behind_iff (fun _ => tellWaiter_iff) fun _ _ => ?_; rk; exact stopTrans_iff

/-! ### _wait_for_data (:530-556) -/
/-- `await self._waiter`, and `self._waiter = None` whatever comes -/
def waitOn : L V := do
  match ← tryL (do let f ← lift (fR "_waiter"); awaitL f) ["BaseException"] with
  | .inl e => do let _ ← lift (fP "_waiter" .none); fail e
  | .inr _ => do let _ ← lift (fP "_waiter" .none); return .none
def WaitOn (w : World) (s : S) (y : R V) : Prop := Caught (fun r : R V => FR "_waiter" s r fun f s => Awaited f w s r fun v s => r = (.ok v, s)) ["BaseException"] y (fun e s => FP "_waiter" .none s fun s => y = (.error e, s)) fun _ s => FP "_waiter" .none s fun s => y = (.ok .none, s)
theorem waitOn_iff {w s y} : WaitOn w s y ↔ Gives waitOn w s y := by
  unfold WaitOn waitOn; refine caught_iff (fun _ => ?_) (fun _ _ => by rk) fun _ _ => by rk
  refine step_iff (fun _ h => fR_iff h) fun _ _ => ?_; rw [← gives_ret]; exact awaited_iff fun _ _ => gives_pure
def waitNew : L V := do let l ← lift (fR "_loop"); let f ← me l "create_future"; let _ ← lift (fP "_waiter" f); waitOn
def WaitNew (w : World) (s : S) (y : R V) : Prop := FR "_loop" s y fun l s => MethK l "create_future" [] [] w s y fun f s => FP "_waiter" f s fun s => WaitOn w s y
theorem waitNew_iff {w s y} : WaitNew w s y ↔ Gives waitNew w s y := by unfold WaitNew waitNew; rk; exact waitOn_iff
/-- n is func_name, as `f'{func_name}'` gives it. -/
def waitData (n : V) : L V := do
  if (← lift (fR "_waiter")) = .none then do
    if (← is (← lift (fR "_eof"))) = true then fail (assertX "_wait_for_data after EOF") else do
      if (← is (← lift (fR "_paused"))) = true then do let _ ← lift (fP "_paused" (.bool false)); let t ← lift (fR "_transport"); let _ ← me t "resume_reading"; waitNew else waitNew
  else do let t ← lift (fmtA n); fail (builtinX "RuntimeError" [] (t ++ cs "() called while another coroutine is already waiting for incoming data"))
def WaitDataAt (n : V) (w : World) (s : S) (y : R V) : Prop := FR "_waiter" s y fun f s => (f = .none → FR "_eof" s y fun e s => Truth e w s y fun e s => (e = true → y = (.error (builtinX "AssertionError" [] (cs "_wait_for_data after EOF")), s)) ∧
    (¬e = true → FR "_paused" s y fun p s => Truth p w s y fun p s => (p = true → FP "_paused" (.bool false) s fun s => FR "_transport" s y fun t s => MethK t "resume_reading" [] [] w s y fun _ s => WaitNew w s y) ∧ (¬p = true → WaitNew w s y))) ∧
  (¬f = .none → FmtA n w s y fun t s => y = (.error (builtinX "RuntimeError" [] (t ++ cs "() called while another coroutine is already waiting for incoming data")), s))
theorem waitData_iff {n w s y} : WaitDataAt n w s y ↔ Gives (waitData n) w s y := by unfold WaitDataAt waitData; rk <;> exact waitNew_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
