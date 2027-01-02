import PyLean.TextLibs.Cpr.Model

/-! Lib/signal.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def sgnHandlers : V := cls "Handlers"
def sgnSignals : V := cls "Signals"
/-- `isinstance(value, int)` -/
def sgnIsInt (v : V) : L Bool := do if isObj v = true then askF "isinstance" [v, cls "int"] [] >>= fun b => return b else return (numOf v).isSome
def SgnIsInt (v : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj v = true → Behind (AskF "isinstance" [v, cls "int"] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj v = true) → y = (.ok ((numOf v).isSome), s))
theorem sgnIsInt_iff {v w s y} : SgnIsInt v w s y ↔ Gives (sgnIsInt v) w s y := by
  unfold SgnIsInt sgnIsInt; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- _int_to_enum(value, enum_klass) (:24-33) -/
def sgnEnum (v k : V) : L V := do let b ← sgnIsInt v; if b = true then do match ← tryL (α := V) (app k [v] [] >>= fun e => return e) ["ValueError"] with | .inl _e => (return v) | .inr e => (return e) else return v
def SgnEnum (v k : V) (w : World) (s : S) (y : R V) : Prop := Behind (SgnIsInt v w s) y fun b s => (b = true → Caught (fun z' : R V => Called k [v] [] w s z' fun e s => z' = (.ok (e), s)) ["ValueError"] y (fun _e s => y = (.ok (v), s)) (fun e s => y = (.ok (e), s))) ∧ (¬b = true → y = (.ok (v), s))
theorem sgnEnum_iff {v k w s y} : SgnEnum v k w s y ↔ Gives (sgnEnum v k) w s y := by
  unfold SgnEnum sgnEnum; exact behind_iff (fun _ => sgnIsInt_iff) fun _ _ => gives_if (caught_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure)
/-- _enum_to_int(value) (:36-43) -/
def sgnInt (v : V) : L V := optL (numOf v) (fun i => (return .int i)) (do match ← tryL (α := V) (fn "int" [v] [] >>= fun i => return i) ["ValueError", "TypeError"] with | .inl _e => (return v) | .inr i => (return i))
def SgnInt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ i, (numOf v) = some i → y = (.ok (.int i), s)) ∧ ((numOf v) = none → Caught (fun z' : R V => On (w.ask "int" [v] s []) z' fun i s => z' = (.ok (i), s)) ["ValueError", "TypeError"] y (fun _e s => y = (.ok (v), s)) (fun i s => y = (.ok (i), s)))
theorem sgnInt_iff {v w s y} : SgnInt v w s y ↔ Gives (sgnInt v) w s y := by
  unfold SgnInt sgnInt; exact optL_iff (fun _ => gives_pure) (caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure))
/-- _wraps(wrapped)(wrapper) (:50-54) -/
def sgnWraps (f g : V) : L V := do let d ← rd f "__doc__"; let _ ← sets g "__doc__" d; return g
def SgnWraps (f g : V) (w : World) (s : S) (y : R V) : Prop := ReadP f "__doc__" w s y fun d s => Put g "__doc__" d w s y fun s => y = (.ok (g), s)
theorem sgnWraps_iff {f g w s y} : SgnWraps f g w s y ↔ Gives (sgnWraps f g) w s y := by
  unfold SgnWraps sgnWraps; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- signal(signalnum, handler) (:57-59) -/
def sgnSignal (n h : V) : L V := do let n ← sgnInt n; let h ← sgnInt h; let r ← fn "_signal.signal" [n, h] []; sgnEnum r sgnHandlers >>= fun r => return r
def SgnSignal (n h : V) (w : World) (s : S) (y : R V) : Prop := Behind (SgnInt n w s) y fun n s => Behind (SgnInt h w s) y fun h s => On (w.ask "_signal.signal" [n, h] s []) y fun r s => Behind (SgnEnum r sgnHandlers w s) y fun r s => y = (.ok (r), s)
theorem sgnSignal_iff {n h w s y} : SgnSignal n h w s y ↔ Gives (sgnSignal n h) w s y := by
  unfold SgnSignal sgnSignal; exact behind_iff (fun _ => sgnInt_iff) fun _ _ => behind_iff (fun _ => sgnInt_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => sgnEnum_iff) fun _ _ => gives_pure
/-- getsignal(signalnum) (:63-65) -/
def sgnGet (n : V) : L V := do let r ← fn "_signal.getsignal" [n] []; sgnEnum r sgnHandlers >>= fun r => return r
def SgnGet (n : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_signal.getsignal" [n] s []) y fun r s => Behind (SgnEnum r sgnHandlers w s) y fun r s => y = (.ok (r), s)
theorem sgnGet_iff {n w s y} : SgnGet n w s y ↔ Gives (sgnGet n) w s y := by
  unfold SgnGet sgnGet; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => sgnEnum_iff) fun _ _ => gives_pure
/-- sigwait(sigset) (:83-85) -/
def sgnWait (g : V) : L V := do let r ← fn "_signal.sigwait" [g] []; sgnEnum r sgnSignals >>= fun r => return r
def SgnWait (g : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_signal.sigwait" [g] s []) y fun r s => Behind (SgnEnum r sgnSignals w s) y fun r s => y = (.ok (r), s)
theorem sgnWait_iff {g w s y} : SgnWait g w s y ↔ Gives (sgnWait g) w s y := by
  unfold SgnWait sgnWait; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => sgnEnum_iff) fun _ _ => gives_pure
/-- A set with the member v more: what is equal to a member is not put into it. -/
def sgnPut (l : List V) (v : V) : List V := if l.any (cprAlike · v) = true then l else l ++ [v]
/-- `{_int_to_enum(x, Signals) for x in r}` -/
def sgnAll (r : V) : L (List V) := (forL r ([] : List V) fun l x => (do let e ← sgnEnum x sgnSignals; return sgnPut l e)) >>= fun l => return l
def SgnAll (r : V) (w : World) (s : S) (y : R (List V)) : Prop := For r ([] : List V) (fun l x s z' => Behind (SgnEnum x sgnSignals w s) z' fun e s => z' = (.ok (sgnPut l e), s)) w s y fun l s => y = (.ok (l), s)
theorem sgnAll_iff {r w s y} : SgnAll r w s y ↔ Gives (sgnAll r) w s y := by
  unfold SgnAll sgnAll; exact for_iff (fun _ _ _ _ => behind_iff (fun _ => sgnEnum_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- _int_to_enum(x, Signals) in the generator: a StopIteration of it gets a RuntimeError. -/
def sgnInside (x : V) : L V := do match ← tryL (α := V) (sgnEnum x sgnSignals >>= fun e => return e) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr e => (return e)
def SgnInside (x : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (SgnEnum x sgnSignals w s) z' fun e s => z' = (.ok (e), s)) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun e s => y = (.ok (e), s))
theorem sgnInside_iff {x w s y} : SgnInside x w s y ↔ Gives (sgnInside x) w s y := by
  unfold SgnInside sgnInside; exact caught_iff (fun _ => behind_iff (fun _ => sgnEnum_iff) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- pthread_sigmask(how, mask) (:70-72) -/
def sgnMask (h m : V) : L V := do let r ← fn "_signal.pthread_sigmask" [h, m] []; let l ← forL r ([] : List V) fun l x => (do let e ← sgnInside x; return sgnPut l e); lift (newM 0 (setOf l)) >>= fun n => return n
def SgnMask (h m : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_signal.pthread_sigmask" [h, m] s []) y fun r s => For r ([] : List V) (fun l x s z' => Behind (SgnInside x w s) z' fun e s => z' = (.ok (sgnPut l e), s)) w s y fun l s => NewD (setOf l) s y fun n s => y = (.ok (n), s)
theorem sgnMask_iff {h m w s y} : SgnMask h m w s y ↔ Gives (sgnMask h m) w s y := by
  unfold SgnMask sgnMask; exact step_iff (fun _ h => on_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => sgnInside_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => gives_pure
/-- sigpending() (:77-78) -/
def sgnPending (_u : Unit) : L V := do let r ← fn "_signal.sigpending" [] []; let l ← sgnAll r; lift (newM 0 (setOf l)) >>= fun n => return n
def SgnPending (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_signal.sigpending" [] s []) y fun r s => Behind (SgnAll r w s) y fun l s => NewD (setOf l) s y fun n s => y = (.ok (n), s)
theorem sgnPending_iff {_u w s y} : SgnPending _u w s y ↔ Gives (sgnPending _u) w s y := by
  unfold SgnPending sgnPending; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => sgnAll_iff) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => gives_pure
/-- valid_signals() (:90-91) -/
def sgnValid (_u : Unit) : L V := do let r ← fn "_signal.valid_signals" [] []; let l ← sgnAll r; lift (newM 0 (setOf l)) >>= fun n => return n
def SgnValid (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_signal.valid_signals" [] s []) y fun r s => Behind (SgnAll r w s) y fun l s => NewD (setOf l) s y fun n s => y = (.ok (n), s)
theorem sgnValid_iff {_u w s y} : SgnValid _u w s y ↔ Gives (sgnValid _u) w s y := by
  unfold SgnValid sgnValid; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => sgnAll_iff) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => gives_pure

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

