import PyLean.TextLibs.Aio.Shown
import PyLean.TextLibs.Aio.Runners

/-! Small parts for the mirrors of Lib/asyncio/base_events.py, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- A list or dict that the body makes: a new object -/
def NewD {β : Type} (d : V) (s : S) (_ : R β) (K : V → S → Prop) : Prop := K (newV s 0 d) s
theorem newD_iff {β : Type} {d} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewD d s y K ↔ y = Then (newM 0 d w s) k := h _ _
/-- The truth of what `o.n(...)` gives -/
def askB (o : V) (n : String) (l : List V) (k : Names) : L Bool := do let v ← me o n l k; lift (truthM v) >>= fun b => return b
def AskB (o : V) (n : String) (l : List V) (k : Names) (w : World) (s : S) (y : R Bool) : Prop := MethK o n l k w s y fun v s => Truth v w s y fun b s => y = (.ok b, s)
theorem askB_iff {o n l k w s y} : AskB o n l k w s y ↔ Gives (askB o n l k) w s y := by
  unfold AskB askB; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- The truth of what the function n of the outside gives -/
def askF (n : String) (l : List V) (k : Names) : L Bool := do let v ← fn n l k; lift (truthM v) >>= fun b => return b
def AskF (n : String) (l : List V) (k : Names) (w : World) (s : S) (y : R Bool) : Prop := On (w.ask n l s k) y fun v s => Truth v w s y fun b s => y = (.ok b, s)
theorem askF_iff {n l k w s y} : AskF n l k w s y ↔ Gives (askF n l k) w s y := by
  unfold AskF askF; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- `except (SystemExit, KeyboardInterrupt)`: whether the exception e is caught there -/
def isExit (e : X) : Bool := ["SystemExit", "KeyboardInterrupt"].any e.is
/-- 0.1, the float -/
def tenth : V := fltV (F64.ofBits 0x3FB999999999999A)
/-- `await` of the waiter u in `try: ... except: o.close(); raise`; the exception that is handled is seen by close(). -/
def waitOr (o u : V) : L V := do match ← tryL (α := V) (awaitL u >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← me o "close" [] (handling e); fail e) | .inr v => (return v)
def WaitOr (o u : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Awaited u w s z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => MethK o "close" [] (handling e) w s y fun _ s => y = (.error e, s)) (fun v s => y = (.ok (v), s))
theorem waitOr_iff {o u w s y} : WaitOr o u w s y ↔ Gives (waitOr o u) w s y := by
  unfold WaitOr waitOr; exact caught_iff (fun _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_raise) (fun _ _ => gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

