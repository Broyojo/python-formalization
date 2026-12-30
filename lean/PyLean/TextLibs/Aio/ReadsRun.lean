import PyLean.TextLibs.Aio.Reads

/-! Lib/asyncio/streams.py:558-790, CPython 3.15.2: the bodies of readline(), readuntil(), read() and readexactly(), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### Small steps -/
/-- `self._buffer.find(sep, k)` for each of the separators l, and the match that ends first -/
def findM (b : T) (l : List V) (k : Nat) : M (Option (Nat × Nat)) := fun _ s => (match l.find? fun x => (rawIn x).isNone with
  | some x => .error (typeX (cs "argument should be integer or bytes-like object, not '" ++ (kindName x ++ cs "'")))
  | none => .ok (bestAt b (l.map fun x => (rawIn x).getD []) k), s)
def FindAt {β : Type} (b : T) (l : List V) (k : Nat) (s : S) (y : R β) (K : Option (Nat × Nat) → S → Prop) : Prop :=
  (∀ p x q, l = p ++ x :: q → (∀ z ∈ p, rawIn z ≠ none) → rawIn x = none → y = (.error (typeX (cs "argument should be integer or bytes-like object, not '" ++ (kindName x ++ cs "'"))), s)) ∧
  (∀ ts : List T, l.map rawIn = ts.map some → ∀ r, BestAt b ts k r → K r s)
theorem findM_iff {β : Type} {b l k w s} {y : R β} {K} {g : Option (Nat × Nat) → S → R β} (h : ∀ v s, K v s ↔ y = g v s) : FindAt b l k s y K ↔ y = Then (findM b l k w s) g := by
  unfold FindAt findM; cases f : l.find? fun x => (rawIn x).isNone with
  | some x =>
    obtain ⟨hx, p, q, e, hp⟩ := List.find?_eq_some_iff_append.1 f
    have hx : rawIn x = none := by simpa using hx
    have hp : ∀ z ∈ p, rawIn z ≠ none := fun z m n => by have := hp z m; rw [n] at this; cases this
    refine ⟨fun g => g.1 p x q e hp hx, fun g => ⟨fun p' x' q' e' h1 h2 => ?_, fun ts m => ?_⟩⟩
    · have xx : x' = x := by
        rw [e] at e'; rcases List.append_eq_append_iff.1 e' with ⟨t, a1, a2⟩ | ⟨t, a1, a2⟩ <;> cases t with
        | nil => simp only [List.nil_append, List.cons.injEq] at a2; first | exact a2.1.symm | exact a2.1
        | cons c t => simp only [List.cons_append, List.cons.injEq] at a2; first | exact absurd hx (h1 x (by rw [a1, a2.1]; simp)) | exact absurd h2 (hp x' (by rw [a1, a2.1]; simp))
      rw [xx]; exact g
    · have : (none : Option T) ∈ ts.map some := by rw [← m, e, ← hx]; simp
      simp at this
  | none =>
    have al : l.map rawIn = (l.map fun x => (rawIn x).getD []).map some := by
      rw [List.map_map]; refine List.map_congr_left fun x m => ?_; have := List.find?_eq_none.1 f x m; revert this; show ¬(rawIn x).isNone = true → rawIn x = some ((rawIn x).getD []); cases rawIn x <;> simp
    refine Iff.trans ⟨fun g => g.2 _ al _ (bestAt_is _ _ _), fun g => ⟨fun p x q e _ n => ?_, fun ts m r hr => ?_⟩⟩ (h _ _)
    · have := List.find?_eq_none.1 f x (by rw [e]; simp); rw [n] at this; exact absurd rfl this
    · rw [al] at m; have m : (l.map fun x => (rawIn x).getD []) = ts := by
        have := congrArg (List.map fun o : Option T => o.getD []) m; simpa only [List.map_map, Function.comp_def, Option.getD_some, List.map_id'] using this
      subst m; rw [bestAt_iff.1 hr]; exact g
/-- The number of bytes that an __index__() gave: one from 0 to 2 ** 63 - 1, as the comparisons before have said -/
def takeI (r : V) : M T := match numOf r with | some i => if 0 ≤ i ∧ i < 9223372036854775808 then takeM i.toNat else raise badShape | none => raise badShape
def TakeI {β : Type} (r : V) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ i : Nat, numOf r = some i → i < 9223372036854775808 → TakeAt i s y K) ∧ ((∀ i : Nat, numOf r = some i → 9223372036854775808 ≤ i) → y = (.error badShape, s))
theorem takeI_iff {β : Type} {r w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TakeI r s y K ↔ y = Then (takeI r w s) k := by
  unfold TakeI takeI; cases numOf r with
  | none => exact ⟨fun g => g.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
  | some i =>
    dsimp only; rw [ite_run, then_ite]; by_cases p : 0 ≤ i ∧ i < 9223372036854775808
    · rw [if_pos p]; exact Iff.trans ⟨fun g => g.1 i.toNat (congrArg some (by omega)) (by omega), fun g => ⟨fun n e _ => (by have e := Option.some.inj e; subst e; exact g), fun q => absurd (q i.toNat (congrArg some (by omega))) (by omega)⟩⟩ (takeM_iff h)
    · rw [if_neg p]; exact ⟨fun g => g.2 fun n e => (by have e := Option.some.inj e; omega), fun g => ⟨fun n e l => absurd (by have e := Option.some.inj e; omega) p, fun _ => g⟩⟩
/-- `self._buffer.take_bytes(n)` for the size n of a caller, which is not negative; b is what is in the buffer. An object is asked for its __index__(). -/
def takeV (b : T) (n : V) : M T := if isObj n = true then do let r ← call "__index__" [n]; let _ ← stillM b; takeI r else match kdOf n with
  | .num i => if 0 ≤ i then takeM i.toNat else raise badShape
  | _ => raise (typeX (cs "n must be an integer or None"))
def TakeV {β : Type} (b : T) (n : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (isObj n = true → On (w.ask "__index__" [n] s) y fun r s => Still b s y fun s => TakeI r s y K) ∧ (¬isObj n = true →
  (∀ i : Nat, kdOf n = .num i → TakeAt i s y K) ∧ (∀ i : Int, kdOf n = .num i → i < 0 → y = (.error badShape, s)) ∧ ((∀ i, kdOf n ≠ .num i) → y = (.error (builtinX "TypeError" [] (cs "n must be an integer or None")), s)))
theorem takeV_iff {β : Type} {b n w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TakeV b n w s y K ↔ y = Then (takeV b n w s) k := by
  unfold TakeV takeV; rw [ite_run, then_ite]; refine if_iff ?_ ?_
  · simp only [bind_run, then_then]; exact on_iff fun _ _ => stillM_iff fun _ _ => takeI_iff h
  · cases kdOf n with
    | num i =>
      dsimp only; by_cases p : 0 ≤ i
      · rw [if_pos p]; obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le p
        exact Iff.trans ⟨fun g => g.1 m rfl, fun g => ⟨fun i q => (by injection q with q; have q := Int.ofNat_inj.1 q; subst q; exact g), fun i q l => (by injection q with q; omega), fun n => absurd rfl (n m)⟩⟩ (takeM_iff h)
      · rw [if_neg p]; exact ⟨fun g => g.2.1 i rfl (by omega), fun g => ⟨fun j q => (by injection q with q; omega), fun _ _ _ => g, fun n => absurd rfl (n i)⟩⟩
    | _ => exact ⟨fun g => g.2.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ => g⟩⟩
/-- `await self._wait_for_data(n)`, and v -/
def waitFor {α : Type} (n : String) (v : α) : L α := do let _ ← coro (waitData (.str (cs n))); return v
def WaitFor {α : Type} (n : String) (v : α) (w : World) (s : S) (y : R α) : Prop := Behind (Coro (WaitDataAt (.str (cs n)) w s)) y fun _ s => y = (.ok v, s)
theorem waitFor_iff {α : Type} {n} {v : α} {w s y} : WaitFor n v w s y ↔ Gives (waitFor n v) w s y := by unfold WaitFor waitFor; exact behind_iff (fun _ => coro_iff fun _ => waitData_iff) fun _ _ => gives_pure
/-- `if self._exception is not None: raise self._exception`, and p behind it -/
def unlessExc {α : Type} (p : L α) : L α := do if (← lift (fR "_exception")) = .none then p else do let e ← lift (fR "_exception"); raiseE e
def UnlessExc {α : Type} (s : S) (y : R α) (K : S → Prop) : Prop := FR "_exception" s y fun e s => (e = .none → K s) ∧ (¬e = .none → FR "_exception" s y fun e s => RaiseE e s y)
theorem unlessExc_iff {α : Type} {p : L α} {K} {w s y} (h : ∀ s, K s ↔ Gives p w s y) : UnlessExc s y K ↔ Gives (unlessExc p) w s y := by
  unfold UnlessExc unlessExc; exact step_iff (fun _ h => fR_iff h) fun _ _ => gives_if (h _) (step_iff (fun _ h => fR_iff h) fun _ _ => raiseE_iff)
/-- The IncompleteReadError for the bytes b, all of the buffer, and what is written for the size -/
def shortT (b e : T) : T := Bd.num b.length ++ (cs " bytes read on a total of " ++ (e ++ cs " expected bytes"))
/-- The bytes that a call gives; the transport may go on. -/
def gaveB (b : T) : L Out := do let _ ← mayResume []; return .val (bytesV b)
def GaveB (b : T) (w : World) (s : S) (y : R Out) : Prop := Behind (MayResumeAt [] w s) y fun _ s => y = (.ok (.val (bytesV b)), s)
theorem gaveB_iff {b w s y} : GaveB b w s y ↔ Gives (gaveB b) w s y := by unfold GaveB gaveB; exact behind_iff (fun _ => mayResume_iff) fun _ _ => gives_pure

/-! ### readuntil() (:589-699) -/
macro "qk" : tactic => `(tactic| repeat' first
  | with_reducible refine step_iff (fun _ h => takeV_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => eqZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => ltZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => gtZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fR_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fP_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => bufM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => takeM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => truth_iff h) fun _ _ => ?_
  | with_reducible refine gives_if ?_ ?_
  | with_reducible exact gives_pure
  | with_reducible exact gives_raise
  | with_reducible exact waitFor_iff
  | exact gives_pure
  | with_reducible exact gaveB_iff)
/-- The end of a turn that has no match: k is offset. -/
def untilWait (k : Nat) : L (Nat ⊕ (Out ⊕ Nat × Nat)) := do
  if (← is (← lift (fR "_eof"))) = true then do let b ← lift bufM; let _ ← lift (fP "_buffer" (barr [])); return .inr (.inl (.short (shortT b (cs "undefined")) b .none)) else waitFor "readuntil" (.inl k)
def UntilWait (k : Nat) (w : World) (s : S) (y : R (Nat ⊕ (Out ⊕ Nat × Nat))) : Prop := FR "_eof" s y fun e s => Truth e w s y fun e s => (e = true → BufAt s y fun b s => FP "_buffer" (.dict (V.list [.meth (cs "bytearray"), .str []])) s fun s =>
  y = (.ok (.inr (.inl (.short (Bd.num b.length ++ (cs " bytes read on a total of " ++ (cs "undefined" ++ cs " expected bytes"))) b .none))), s)) ∧ (¬e = true → WaitFor "readuntil" (.inl k) w s y)
theorem untilWait_iff {k w s y} : UntilWait k w s y ↔ Gives (untilWait k) w s y := by unfold UntilWait untilWait; qk
/-- One turn of the while loop: k is offset, i and j are min_seplen and max_seplen. -/
def untilTurn (q : List V × Nat × Nat) (k : Nat) : L (Nat ⊕ (Out ⊕ Nat × Nat)) := do
  let b ← lift bufM
  if q.2.1 + k ≤ b.length then do
    match ← lift (findM b q.1 k) with
    | some m => return .inr (.inr m)
    | none => do
      let l ← lift (fR "_limit")
      if (← is (← lift (gtZ (.int (b.length + 1 - q.2.2 : Nat)) l))) = true then return .inr (.inl (.over (cs "Separator is not found, and chunk exceed the limit") (b.length + 1 - q.2.2))) else untilWait (b.length + 1 - q.2.2)
  else untilWait k
def UntilTurn (q : List V × Nat × Nat) (w : World) (k : Nat) (s : S) (y : R (Nat ⊕ (Out ⊕ Nat × Nat))) : Prop := BufAt s y fun b s => (q.2.1 + k ≤ b.length → FindAt b q.1 k s y fun r s => (∀ m, r = some m → y = (.ok (.inr (.inr m)), s)) ∧
  (r = none → FR "_limit" s y fun l s => GtZ (.int (b.length + 1 - q.2.2 : Nat)) l w s y fun c s => Truth c w s y fun c s =>
    (c = true → y = (.ok (.inr (.inl (.over (cs "Separator is not found, and chunk exceed the limit") (b.length + 1 - q.2.2)))), s)) ∧ (¬c = true → UntilWait (b.length + 1 - q.2.2) w s y))) ∧ (¬q.2.1 + k ≤ b.length → UntilWait k w s y)
theorem untilTurn_iff {q w k s y} : UntilTurn q w k s y ↔ Gives (untilTurn q k) w s y := by
  unfold UntilTurn untilTurn; refine step_iff (fun _ h => bufM_iff h) fun b _ => gives_if (step_iff (fun _ h => findM_iff h) fun r _ => ?_) untilWait_iff
  rw [opt_two]; cases r with
  | some m => exact gives_pure
  | none => dsimp only; qk; exact untilWait_iff
/-- Behind the loop: r is what the loop ended with. -/
def untilEnd (r : Out ⊕ Nat × Nat) : L Out := do
  match r with
  | .inl o => return o
  | .inr m => do
    let l ← lift (fR "_limit")
    if (← is (← lift (gtZ (.int m.1) l))) = true then return .over (cs "Separator is found, but chunk is longer than limit") m.1 else do let c ← lift (takeM m.2); gaveB c
def UntilEnd (r : Out ⊕ Nat × Nat) (w : World) (s : S) (y : R Out) : Prop := (∀ o, r = .inl o → y = (.ok o, s)) ∧ (∀ i e, r = .inr (i, e) → FR "_limit" s y fun l s => GtZ (.int i) l w s y fun c s => Truth c w s y fun c s =>
  (c = true → y = (.ok (.over (cs "Separator is found, but chunk is longer than limit") i), s)) ∧ (¬c = true → TakeAt e s y fun c s => GaveB c w s y))
theorem untilEnd_iff {r w s y} : UntilEnd r w s y ↔ Gives (untilEnd r) w s y := by
  unfold UntilEnd untilEnd; cases r with
  | inl o => exact Iff.trans ⟨fun g => g.1 o rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ _ e => by cases e⟩⟩ gives_pure
  | inr m => obtain ⟨i, e⟩ := m; refine Iff.trans ⟨fun g => g.2 i e rfl, fun g => ⟨fun _ e => (by cases e), fun _ _ e => by cases e; exact g⟩⟩ ?_; qk
/-- a is the separator, which may be left out. -/
def readUntil (a : Option V) : L Out := do
  let q ← lift (sepsM (dflt a (bytesV [10])))
  unlessExc do let r ← loop (untilTurn q) 0; untilEnd r
def ReadUntilAt (a : Option V) (w : World) (s : S) (y : R Out) : Prop := ∀ v, Arg a (bytesV [10]) v → SepsAt v s y fun q s => UnlessExc s y fun s => Behind (Runs (UntilTurn q w) 0 s) y fun r s => UntilEnd r w s y
theorem readUntil_iff {a w s y} : ReadUntilAt a w s y ↔ Gives (readUntil a) w s y := by
  unfold ReadUntilAt readUntil; rw [one_iff fun _ => arg_iff]
  exact step_iff (fun _ h => seps_iff h) fun _ _ => unlessExc_iff fun _ => behind_iff (fun _ => gives_loop (At := UntilTurn _ _) (step := untilTurn _) fun _ _ _ => untilTurn_iff) fun _ _ => untilEnd_iff

/-! ### readline() (:558-587), __aiter__ and __anext__ (:783-790) -/
/-- `except LimitOverrunError as e`: t is its text and n its consumed. -/
def lineOver (t : T) (n : Nat) : L Out := do
  let b ← lift bufM
  let _ ← lift (fP "_buffer" (barr (if stands b [10] n = true then b.drop (n + 1) else [])))
  let _ ← mayResume (handling (builtinX "LimitOverrunError" [] t))
  fail (builtinX "ValueError" [] t)
def LineOver (t : T) (n : Nat) (w : World) (s : S) (y : R Out) : Prop := BufAt s y fun b s => ∀ c, (∀ a r, b = a ++ [10] ++ r → a.length = n → c = r) → (¬Stands b [10] n → c = []) →
  FP "_buffer" (.dict (V.list [.meth (cs "bytearray"), .str c])) s fun s => Behind (MayResumeAt [(cs "sys.exception()", excObj (builtinX "LimitOverrunError" [] t))] w s) y fun _ s => y = (.error (builtinX "ValueError" [] t), s)
theorem lineOver_iff {t n w s y} : LineOver t n w s y ↔ Gives (lineOver t n) w s y := by
  unfold LineOver lineOver; refine step_iff (fun _ h => bufM_iff h) fun b s => ?_
  refine Iff.trans ⟨fun g => g (if stands b [10] n = true then b.drop (n + 1) else []) (fun a r e l => ?_) (fun h => if_neg fun g => h (stands_iff.2 g)), fun g c h1 h2 => ?_⟩
    (step_iff (fun _ h => fP_iff h) fun _ _ => behind_iff (fun _ => mayResume_iff) fun _ _ => gives_raise)
  · rw [if_pos (stands_iff.1 ⟨a, r, e, l⟩), e, ← l]; simp
  · have : c = if stands b [10] n = true then b.drop (n + 1) else [] := by
      by_cases st : stands b [10] n = true
      · obtain ⟨a, r, e, l⟩ := stands_iff.2 st; rw [if_pos st, h1 a r e l, e, ← l]; simp
      · rw [if_neg st]; exact h2 fun g => st (stands_iff.1 g)
    rw [this]; exact g
/-- An exception of the two classes that somebody set with set_exception() is outside of the law. -/
def readLine (_ : Unit) : L Out := do
  match ← tryL (coro (readUntil (some (bytesV [10])))) ["IncompleteReadError", "LimitOverrunError"] with
  | .inl _ => fail badShape
  | .inr (.val v) => return .val v
  | .inr (.short _ b _) => return .val (bytesV b)
  | .inr (.over t n) => lineOver t n
def ReadLineAt (_ : Unit) (w : World) (s : S) (y : R Out) : Prop := Caught (Coro (ReadUntilAt (some (bytesV [10])) w s)) ["IncompleteReadError", "LimitOverrunError"] y (fun _ s => y = (.error badShape, s)) fun o s =>
  (∀ v, o = .val v → y = (.ok (.val v), s)) ∧ (∀ t b n, o = .short t b n → y = (.ok (.val (bytesV b)), s)) ∧ (∀ t n, o = .over t n → LineOver t n w s y)
theorem readLine_iff {a w s y} : ReadLineAt a w s y ↔ Gives (readLine a) w s y := by
  unfold ReadLineAt readLine; refine caught_iff (fun _ => coro_iff fun _ => readUntil_iff) (fun _ _ => gives_raise) fun o _ => ?_
  cases o with
  | val v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ _ _ e => (by cases e), fun _ _ e => by cases e⟩⟩ gives_pure
  | short t b n => exact Iff.trans ⟨fun g => g.2.1 t b n rfl, fun g => ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e; exact g), fun _ _ e => by cases e⟩⟩ gives_pure
  | over t n => exact Iff.trans ⟨fun g => g.2.2 t n rfl, fun g => ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => by cases e; exact g⟩⟩ lineOver_iff
def aiter (v : V) : L V := return v
def AiterAt (v : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok v, s)
theorem aiter_iff {v w s y} : AiterAt v w s y ↔ Gives (aiter v) w s y := gives_pure
/-- The line of an iteration; `b''` is its end. -/
def anext (_ : Unit) : L Out := do let v ← coro (readLine ()); if v = .val (bytesV []) then fail (builtinX "StopAsyncIteration" []) else return v
def AnextAt (_ : Unit) (w : World) (s : S) (y : R Out) : Prop := Behind (Coro (ReadLineAt () w s)) y fun v s => (v = .val (bytesV []) → y = (.error (builtinX "StopAsyncIteration" []), s)) ∧ (¬v = .val (bytesV []) → y = (.ok v, s))
theorem anext_iff {a w s y} : AnextAt a w s y ↔ Gives (anext a) w s y := by unfold AnextAt anext; exact behind_iff (fun _ => coro_iff fun _ => readLine_iff) fun _ _ => gives_if gives_raise gives_pure

/-! ### read() (:701-746) and readexactly() (:748-781) -/
def noBytes : L T := return []
/-- read(n) for an n that is not negative; neg is what is done for a negative one. -/
def readN (neg : L T) (n : V) : L T := unlessExc do
  if (← is (← lift (eqZ n (.int 0)))) = true then return [] else do
    if (← is (← lift (ltZ n (.int 0)))) = true then neg else do
      let b ← lift bufM; let e ← (if b = [] then do let e ← is (← lift (fR "_eof")); return !e else return false)
      let _ ← (if e = true then waitFor "read" () else return ())
      let b ← lift bufM
      let m ← lift (ltZ n (.int b.length)); let m ← is m; let _ ← lift (stillM b)
      let c ← lift (takeV b (if m = true then n else .int b.length))
      let _ ← mayResume []; return c
def ReadN (Neg : S → R T → Prop) (n : V) (w : World) (s : S) (y : R T) : Prop := UnlessExc s y fun s => EqZ w y n (.int 0) s fun z s => Truth z w s y fun z s => (z = true → y = (.ok [], s)) ∧ (¬z = true → LtZ n (.int 0) w s y fun g s => Truth g w s y fun g s => (g = true → Neg s y) ∧ (¬g = true →
  BufAt s y fun b s => Behind (fun r : R Bool => (b = [] → FR "_eof" s r fun e s => Truth e w s r fun e s => r = (.ok (!e), s)) ∧ (¬b = [] → r = (.ok false, s))) y fun e s => Behind (fun r : R Unit => (e = true → WaitFor "read" () w s r) ∧ (¬e = true → r = (.ok (), s))) y fun _ s =>
  BufAt s y fun b s => LtZ n (.int b.length) w s y fun m s => Truth m w s y fun m s => Still b s y fun s => ∀ q, (m = true → q = n) → (¬m = true → q = .int b.length) → TakeV b q w s y fun c s => Behind (MayResumeAt [] w s) y fun _ s => y = (.ok c, s)))
theorem readN_iff {Neg neg n w s y} (h : ∀ s y, Neg s y ↔ Gives neg w s y) : ReadN Neg n w s y ↔ Gives (readN neg n) w s y := by
  unfold ReadN readN; refine unlessExc_iff fun _ => ?_
  refine step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if gives_pure ?_
  refine step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (h _ _) ?_
  refine step_iff (fun _ h => bufM_iff h) fun _ _ => behind_iff (fun _ => gives_if (by qk) gives_pure) fun _ _ => behind_iff (fun _ => gives_if waitFor_iff gives_pure) fun _ _ => ?_
  refine step_iff (fun _ h => bufM_iff h) fun b _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun m _ => step_iff (fun _ h => stillM_iff h) fun _ _ => ?_
  refine Iff.trans ⟨fun g => g (if m = true then n else .int b.length) (fun e => if_pos e) (fun e => if_neg e), fun g q h1 h2 => ?_⟩ (step_iff (fun _ h => takeV_iff h) fun _ _ => behind_iff (fun _ => mayResume_iff) fun _ _ => gives_pure)
  by_cases e : m = true
  · rw [h1 e]; rw [if_pos e] at g; exact g
  · rw [h2 e]; rw [if_neg e] at g; exact g
/-- A turn of `while block := await self.read(self._limit)`: a is what is joined. A negative limit, which __init__ refuses, is outside of the law. -/
def allTurn (a : T) : L (T ⊕ T) := do let l ← lift (fR "_limit"); let b ← coro (readN (fail badShape) l); if b = [] then return .inr a else return .inl (a ++ b)
def AllTurn (w : World) (a : T) (s : S) (y : R (T ⊕ T)) : Prop := FR "_limit" s y fun l s => Behind (Coro (ReadN (fun s y => y = (.error badShape, s)) l w s)) y fun b s => (b = [] → y = (.ok (.inr a), s)) ∧ (¬b = [] → y = (.ok (.inl (a ++ b)), s))
theorem allTurn_iff {w a s y} : AllTurn w a s y ↔ Gives (allTurn a) w s y := by
  unfold AllTurn allTurn; exact step_iff (fun _ h => fR_iff h) fun _ _ => behind_iff (fun _ => coro_iff fun _ => readN_iff fun _ _ => gives_raise) fun _ _ => gives_if gives_pure gives_pure
/-- a is n, which may be left out. -/
def readR (a : Option V) : L Out := do let b ← readN (loop allTurn []) (dflt a (.int (-1))); return .val (bytesV b)
def ReadRAt (a : Option V) (w : World) (s : S) (y : R Out) : Prop := ∀ n, Arg a (.int (-1)) n → Behind (ReadN (Runs (AllTurn w) []) n w s) y fun b s => y = (.ok (.val (bytesV b)), s)
theorem readR_iff {a w s y} : ReadRAt a w s y ↔ Gives (readR a) w s y := by
  unfold ReadRAt readR; rw [one_iff fun _ => arg_iff]; exact behind_iff (fun _ => readN_iff fun _ _ => gives_loop (At := AllTurn _) (step := allTurn) fun _ _ _ => allTurn_iff) fun _ _ => gives_pure
def exactTurn (n : V) (_ : Unit) : L (Unit ⊕ Out) := do
  let b ← lift bufM
  if (← is (← lift (ltZ (.int b.length) n))) = true then do
    if (← is (← lift (fR "_eof"))) = true then do let b ← lift bufM; let _ ← lift (fP "_buffer" (barr [])); let t ← lift (if n = .none then return cs "undefined" else repA n); return .inr (.short (shortT b t) b n) else waitFor "readexactly" (.inl ())
  else do let b ← lift bufM; let c ← lift (takeV b n); let o ← gaveB c; return .inr o
def ExactTurn (n : V) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ Out)) : Prop := BufAt s y fun b s => LtZ (.int b.length) n w s y fun c s => Truth c w s y fun c s => (c = true → FR "_eof" s y fun e s => Truth e w s y fun e s =>
    (e = true → BufAt s y fun b s => FP "_buffer" (.dict (V.list [.meth (cs "bytearray"), .str []])) s fun s => (n = .none → y = (.ok (.inr (.short (Bd.num b.length ++ (cs " bytes read on a total of " ++ (cs "undefined" ++ cs " expected bytes"))) b n)), s)) ∧
      (¬n = .none → RepW w y .whole n s fun t s => y = (.ok (.inr (.short (Bd.num b.length ++ (cs " bytes read on a total of " ++ (t ++ cs " expected bytes"))) b n)), s))) ∧ (¬e = true → WaitFor "readexactly" (.inl ()) w s y)) ∧
  (¬c = true → BufAt s y fun b s => TakeV b n w s y fun c s => Behind (GaveB c w s) y fun o s => y = (.ok (.inr o), s))
theorem exactTurn_iff {n w a s y} : ExactTurn n w a s y ↔ Gives (exactTurn n a) w s y := by
  unfold ExactTurn exactTurn; refine step_iff (fun _ h => bufM_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if ?_ ?_
  · refine step_iff (fun _ h => fR_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if ?_ waitFor_iff
    refine step_iff (fun _ h => bufM_iff h) fun _ _ => step_iff (fun _ h => fP_iff h) fun _ _ => ?_
    by_cases e : n = .none
    · rw [if_pos e]; exact Iff.trans ⟨fun g => g.1 e, fun g => ⟨fun _ => g, fun n => absurd e n⟩⟩ (step_iff (P := y = _) (K := fun t s => y = (.ok (.inr (.short (shortT _ t) _ n)), s)) (fun k h => h _ _) fun _ _ => gives_pure)
    · rw [if_neg e]; exact Iff.trans ⟨fun g => g.2 e, fun g => ⟨fun n => absurd n e, fun _ => g⟩⟩ (step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure)
  · exact step_iff (fun _ h => bufM_iff h) fun _ _ => step_iff (fun _ h => takeV_iff h) fun _ _ => behind_iff (fun _ => gaveB_iff) fun _ _ => gives_pure
def readExactly (n : V) : L Out := do
  if (← is (← lift (ltZ n (.int 0)))) = true then fail (builtinX "ValueError" [] (cs "readexactly size can not be less than zero")) else
    unlessExc do if (← is (← lift (eqZ n (.int 0)))) = true then return .val (bytesV []) else loop (exactTurn n) ()
def ReadExactlyAt (n : V) (w : World) (s : S) (y : R Out) : Prop := LtZ n (.int 0) w s y fun g s => Truth g w s y fun g s => (g = true → y = (.error (builtinX "ValueError" [] (cs "readexactly size can not be less than zero")), s)) ∧
  (¬g = true → UnlessExc s y fun s => EqZ w y n (.int 0) s fun z s => Truth z w s y fun z s => (z = true → y = (.ok (.val (bytesV [])), s)) ∧ (¬z = true → Runs (ExactTurn n w) () s y))
theorem readExactly_iff {n w s y} : ReadExactlyAt n w s y ↔ Gives (readExactly n) w s y := by
  unfold ReadExactlyAt readExactly; refine step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if gives_raise (unlessExc_iff fun _ => ?_)
  exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if gives_pure (gives_loop (At := ExactTurn _ _) (step := exactTurn _) fun _ _ _ => exactTurn_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
