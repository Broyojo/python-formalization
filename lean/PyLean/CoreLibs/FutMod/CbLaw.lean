import PyLean.CoreLibs.FutMod.FutThm

/-! The callbacks of a `Future`, for all schedules of threads that call `add_done_callback`, `set_result`, `set_exception`, `cancel`, `set_running_or_notify_cancel` and `result`: the statement, and the bodies as a machine. `_invoke_callbacks` is its mirrored body here. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.ThreadMod
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run tryX finallyX Tries tries_congr cs)
open PyLean.CoreLibs.SubprocMod (isExcP)

inductive BCall where
  | fut (c : FCall) | add (i : Nat)
  deriving DecidableEq
def cbV (i : Nat) : V := .pr (.at 4 (cs "callback")) (.int i)
def cbsV : V := .at 4 (cs "callbacks")
/-- What the call of a callback answers if it raises `e` -/
def failV (e : V) : V := .pr (.at 9 []) e
def failed : V → Option V | .pr (.at 9 []) e => some e | _ => none
/-- The fields of the future as before; `_done_callbacks`; how far the loop of each thread is; and the callbacks that have been called, the newest first -/
structure BS where
  f : FS := {}
  cbs : List Nat := []
  pos : Nat → Nat := fun _ => 0
  did : List Nat := []
def cbOf : V → Option Nat | .pr (.at 4 _) (.int i) => some i.toNat | _ => none
/-- A callback gives anything or raises one of `es`. A list iterator looks at the list each time that it is asked. -/
def bexec (es : List V) (t : Nat) (r : Req) (s : BS) : List (Option Ans × BS) := match r with
  | .attr "_done_callbacks" _ => [(some (.ok cbsV), s)]
  | .call "_.append(_)" a => (match cbOf (a[1]?.getD noneV) with | some i => [(some (.ok noneV), { s with cbs := s.cbs ++ [i] })] | none => [])
  | .call "iter(_)" a => if a = [cbsV] then [(some (.ok cbsV), { s with pos := upd s.pos t 0 })] else [(some (.ok noneV), s)]
  | .call "next(_)" _ => (match s.cbs[s.pos t]? with | some i => [(some (.ok (cbV i)), { s with pos := upd s.pos t (s.pos t + 1) })] | none => [(some (.ok noneV), s)])
  | .call "_(_)" a => (match cbOf (a.headD noneV) with | some i => (noneV :: es.map failV).map fun v => (some (.ok v), { s with did := i :: s.did }) | none => [])
  | .call "LOGGER.exception(_, _)" _ => [(some (.ok noneV), s)]
  | r => (fexec t r s.f).map fun x => (x.1, { s with f := x.2 })
/-- The world of `_invoke_callbacks`: what `next(_)` gives is a callback, or None at the end; a callback can raise. -/
def BI (t : Nat) : World Rec V := { FW t with
  next := fun o => do let v ← asksFor (.call "next(_)" [o]); return if v = noneV then none else some v
  call := fun n a => if n = "_(_)" then (do let v ← asksFor (.call n a); match failed v with | some e => raise e | none => return v) else (FW t).call n a }
/-- The bodies: `_invoke_callbacks`, `add_done_callback` and `cancel` -/
structure BBodies where
  inv : Nat → World Rec V → V → M Rec V V := fun n W => futureInvokeCallbacks W n
  add : World Rec V → V × V → M Rec V V := fun W => futureAddDoneCallback W
  cancel : World Rec V → V → M Rec V V := fun W => futureCancel W
def BW (B : BBodies) (n t : Nat) : World Rec V := { FW t with
  call := fun m a => if m = "_._invoke_callbacks()" then B.inv n (BI t) (a.headD noneV) else (BI t).call m a }
def bbody (B : BBodies) (n t : Nat) : BCall → M Rec V V
  | .fut (.set false v) => futureSetResult (BW B n t) n (selfV, v)
  | .fut (.set true v) => futureSetException (BW B n t) n (selfV, v)
  | .fut .cancel => B.cancel (BW B n t) selfV
  | .fut .run => futureSetRunningOrNotifyCancel (BW B n t) n selfV
  | .fut (.result l) => futureResult (BW B n t) (selfV, some (limitV l))
  | .add i => B.add (BW B n t) (selfV, cbV i)
def bsys (B : BBodies) (es : List V) : Sys BS BCall := ⟨bbody B, bexec es⟩

/-! ### The law -/

/-- Each callback is added by one call: `i` is the name of the call, so that a function that is added twice has two names. -/
def Apart (g : G BS BCall) : Prop := (∀ t u i h h', g.run t = some (.add i, h) → g.run u = some (.add i, h') → t = u) ∧ (∀ t i h x, g.run t = some (.add i, h) → x ∈ g.log → x.2.1 ≠ .add i) ∧
  g.log.Pairwise fun x y => ∀ i, x.2.1 = .add i → y.2.1 ≠ .add i
def CallbackLawOf (B : BBodies) : Prop := ∀ (es : List V) (g : G BS BCall), (∀ e ∈ es, isExcP "Exception" e = true) → Reach (bsys B es) {} g → Apart g →
  g.s.did.Nodup ∧ (g.s.did ≠ [] → finOf g.s.f ≠ none) ∧ (∀ i ∈ g.s.did, (∃ x ∈ g.log, x.2.1 = .add i) ∨ ∃ t h, g.run t = some (.add i, h)) ∧
  (∀ x ∈ g.log, ∀ i, x.2.1 = .add i → x.2.2 = .ok noneV) ∧
  ((∀ t, g.run t = none) → finOf g.s.f ≠ none → ∀ x ∈ g.log, ∀ i, x.2.1 = .add i → i ∈ g.s.did)
def CallbackLaw : Prop := CallbackLawOf {}

/-! ### The machine -/

inductive BPc where
  | o (p : FPc)
  /-- `_invoke_callbacks`: `iter`, `next`, the callback, the logger -/
  | q1 (r l : V) | q2 (r it : V) | q3 (r it c : V) | q4 (r it : V)
  | a0 (i : Nat) | a1 (i : Nat) (k : V) | a2 (i : Nat) (k : V) | a3 (i : Nat) (k : V) | a4 (i : Nat) (k l : V) | ax (i : Nat) (k : V) | ay (i : Nat) (k : V) | a5 (i : Nat) | a6 (i : Nat)
def isI : FPc → Bool
  | .s0 _ _ => false
  | .s1 _ _ _ => false
  | .s2 _ _ _ => false
  | .sx _ => false
  | .s3 _ _ _ => false
  | .s4 _ => false
  | .s5 _ => false
  | .s6 _ _ => false
  | .s7 _ => false
  | .s8 _ _ => false
  | .c0 => false
  | .c1 _ => false
  | .c2 _ => false
  | .c3 _ => false
  | .c4 _ => false
  | .c5 _ => false
  | .c6 _ _ => false
  | .r0 => false
  | .r1 _ => false
  | .r2 _ => false
  | .r3 _ => false
  | .r4 _ => false
  | .r5 _ _ => false
  | .r6 _ => false
  | .r7 _ => false
  | .r8 _ => false
  | .r9 _ _ => false
  | .r10 _ _ _ => false
  | .g0 _ => false
  | .g1 _ _ => false
  | .g2 _ _ _ => false
  | .g3 _ _ _ => false
  | .g4 _ => false
  | .g5 _ => false
  | .g6 _ => false
  | .g7 _ _ => false
  | .g8 _ _ _ => false
  | .x _ _ => false
  | .xe _ _ => false
  | .xi _ _ => false
  | .i _ => true
  | .done _ => false
def logT : V := .at 2 (cs "exception calling callback for %r")
def bview : BPc → Req ⊕ Ans
  | .o (.i _) => .inl (.attr "_done_callbacks" selfV)
  | .o p => fview p
  | .q1 _ l => .inl (.call "iter(_)" [l])
  | .q2 _ it => .inl (.call "next(_)" [it])
  | .q3 _ _ c => .inl (.call "_(_)" [c, selfV])
  | .q4 _ _ => .inl (.call "LOGGER.exception(_, _)" [logT, selfV])
  | .a0 _ => .inl (.attr "_condition" selfV)
  | .a1 _ k => .inl (.call "_.__enter__()" [k])
  | .a2 _ _ => .inl (.attr "_state" selfV)
  | .a3 _ _ => .inl (.attr "_done_callbacks" selfV)
  | .a4 i _ l => .inl (.call "_.append(_)" [l, cbV i])
  | .ax _ k | .ay _ k => .inl (.call "_.__exit__(_)" [k, noneV])
  | .a5 i => .inl (.call "_(_)" [cbV i, selfV])
  | .a6 _ => .inl (.call "LOGGER.exception(_, _)" [logT, selfV])
def bnext (t : Nat) : BPc → V → BPc
  | .o (.i r), l => .q1 r l
  | .o p, v => .o (fnext t p v)
  | .q1 r _, it => .q2 r it
  | .q2 r it, c => if c = noneV then .o (.done (.ok r)) else .q3 r it c
  | .q3 r it _, v => match failed v with | some e => if isExcP "Exception" e = true then .q4 r it else .o (.done (.error e)) | none => .q2 r it
  | .q4 r it, _ => .q2 r it
  | .a0 i, k => .a1 i k
  | .a1 i k, _ => .a2 i k
  | .a2 i k, st => if st = sC then .ay i k else if st = sN then .ay i k else if st = sF then .ay i k else .a3 i k
  | .a3 i k, l => .a4 i k l
  | .a4 i k _, _ => .ax i k
  | .ax _ _, _ => .o (.done (.ok noneV))
  | .ay i _, _ => .a5 i
  | .a5 i, v => match failed v with | some e => if isExcP "Exception" e = true then .a6 i else .o (.done (.error e)) | none => .o (.done (.ok noneV))
  | .a6 _, _ => .o (.done (.ok noneV))
def bmach : Mach BCall BPc := ⟨fun t c => match c with | .fut c => .o (finit t c) | .add i => .a0 i, bview, bnext⟩

/-! ### The machine is the bodies -/
section
variable {t m : Nat} {n : String} {o v : V} {a : List V} {u : Rec} {e : V → Rec → Prop}
theorem bw_attr {k : V → Rec → Prop} : Tries ((BW {} m t).attr n o u) k e ↔ Tries (asksFor (.attr n o) u) k e := Iff.rfl
theorem bw_set {k : Unit → Rec → Prop} : Tries ((BW {} m t).setattr n o v u) k e ↔ Tries (asksFor (.set n o v) u) (fun _ u => k () u) e := fw_set (t := t)
theorem bw_get {k : V → Rec → Prop} : Tries ((BW {} m t).call "_.__get_result()" [o] u) k e ↔ Tries (futureGetResult (RW [] t) o u) k e := Iff.rfl
theorem bw_inv {k : V → Rec → Prop} : Tries ((BW {} m t).call "_._invoke_callbacks()" [o] u) k e ↔ Tries (futureInvokeCallbacks (BI t) m o u) k e := Iff.rfl
theorem bi_run {k : V → Rec → Prop} : Tries ((BI t).call "_(_)" a u) k e ↔ Tries (asksFor (.call "_(_)" a) u) (fun v u => match failed v with | some x => e x u | none => k v u) e := by
  show Tries ((asksFor (.call "_(_)" a) >>= fun v => (match failed v with | some e => raise e | none => pure v : M Rec V V)) u) k e ↔ _
  rw [tries_bind]; refine tries_congr (fun v s => ?_) fun _ _ => Iff.rfl
  cases failed v <;> simp only [tries_raise, tries_pure]
theorem bw_run {k : V → Rec → Prop} : Tries ((BW {} m t).call "_(_)" a u) k e ↔ Tries (asksFor (.call "_(_)" a) u) (fun v u => match failed v with | some x => e x u | none => k v u) e := bi_run (t := t)
theorem bi_call {k : V → Rec → Prop} (h : n ≠ "_(_)") (h' : n ≠ "_.__get_result()") : Tries ((BI t).call n a u) k e ↔ Tries ((RW [] t).call n a u) k e := by
  show Tries ((if n = "_(_)" then _ else _ : M Rec V V) u) k e ↔ _; rw [if_neg h]; exact fw_call h'
theorem bi_next {k : Option V → Rec → Prop} : Tries ((BI t).next o u) k e ↔ Tries (asksFor (.call "next(_)" [o]) u) (fun v u => if v = noneV then k none u else k (some v) u) e := by
  show Tries ((asksFor (.call "next(_)" [o]) >>= fun v => (pure (if v = noneV then none else some v) : M Rec V (Option V))) u) k e ↔ _
  rw [tries_bind]; exact tries_congr (fun v s => by rw [tries_pure]; split <;> rfl) fun _ _ => Iff.rfl
theorem bw_call {k : V → Rec → Prop} (h : n ≠ "_(_)") (h' : n ≠ "_.__get_result()") (h2 : n ≠ "_._invoke_callbacks()") : Tries ((BW {} m t).call n a u) k e ↔ Tries ((RW [] t).call n a u) k e := by
  show Tries ((if n = "_._invoke_callbacks()" then _ else _ : M Rec V V) u) k e ↔ _; rw [if_neg h2]; exact bi_call h h'
theorem bw_in {k : Bool → Rec → Prop} : Tries ((BW {} m t).test "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}" [o] u) k e ↔ k (doneV o) u := tries_pure
theorem bw_test {k : Bool → Rec → Prop} (h : n ≠ "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}") (h' : n ≠ "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED'}") : Tries ((BW {} m t).test n a u) k e ↔ Tries ((RW [] t).test n a u) k e := fw_test h h'
theorem bw_next {k : Option V → Rec → Prop} : Tries ((BW {} m t).next o u) k e ↔ k none u := tries_pure
theorem bw_text {k : T → Rec → Prop} : Tries ((BW {} m t).text o u) k e ↔ k (textOf o) u := tries_pure
theorem bw_repr {k : T → Rec → Prop} : Tries ((BW {} m t).repr o u) k e ↔ k reprF u := tries_pure
theorem bw_none : (BW {} m t).none = .at 0 [] := rfl
theorem bw_bool {b : Bool} : (BW {} m t).bool b = boolV b := rfl
theorem bw_str {l : T} : (BW {} m t).str l = .at 2 l := rfl
theorem bw_s {l : String} : (BW {} m t).s l = .at 2 (cs l) := rfl
theorem bw_exc {l : List V} : (BW {} m t).exc n l = excV n l := rfl
theorem bw_isExc : (BW {} m t).isExc n v = isExcP n v := rfl
theorem bi_s {l : String} : (BI t).s l = .at 2 (cs l) := rfl
theorem bi_none : (BI t).none = .at 0 [] := rfl
theorem bi_attr {k : V → Rec → Prop} : Tries ((BI t).attr n o u) k e ↔ Tries (asksFor (.attr n o) u) k e := Iff.rfl
theorem bi_isExc : (BI t).isExc n v = isExcP n v := rfl
theorem bw_over {β : Type} {n : Nat} {b : β} {body : β → V → M Rec V β} : PyLean.TextLibs.Op.over (BW {} m t) (n + 1) o b body = (do let _ ← (BW {} m t).call "iter(_)" [o]; return b) := by
  funext u; unfold PyLean.TextLibs.Op.over forX; rw [bind_run, bind_run]
  rcases (BW {} m t).call "iter(_)" [o] u with ⟨e | a, s1⟩ <;> rfl
end
section
variable {t : Nat} {r l v k it c : V} {i : Nat} {p : FPc}
theorem stopE : isExcP "Exception" stopV = false := by decide
theorem bdone (t : Nat) (o : Ans) (h : List V) : h.foldl (bnext t) (.o (.done o)) = .o (.done o) := by
  induction h with | nil => rfl | cons _ _ ih => exact ih
theorem bo_s0 {x0} {x1} : bnext t (.o (.s0 x0 x1)) v = .o (fnext t (.s0 x0 x1) v) := rfl
theorem bw_s0 {x0} {x1} : bview (.o (.s0 x0 x1)) = fview (.s0 x0 x1) := rfl
theorem bo_s1 {x0} {x1} {x2} : bnext t (.o (.s1 x0 x1 x2)) v = .o (fnext t (.s1 x0 x1 x2) v) := rfl
theorem bw_s1 {x0} {x1} {x2} : bview (.o (.s1 x0 x1 x2)) = fview (.s1 x0 x1 x2) := rfl
theorem bo_s2 {x0} {x1} {x2} : bnext t (.o (.s2 x0 x1 x2)) v = .o (fnext t (.s2 x0 x1 x2) v) := rfl
theorem bw_s2 {x0} {x1} {x2} : bview (.o (.s2 x0 x1 x2)) = fview (.s2 x0 x1 x2) := rfl
theorem bo_sx {x0} : bnext t (.o (.sx x0)) v = .o (fnext t (.sx x0) v) := rfl
theorem bw_sx {x0} : bview (.o (.sx x0)) = fview (.sx x0) := rfl
theorem bo_s3 {x0} {x1} {x2} : bnext t (.o (.s3 x0 x1 x2)) v = .o (fnext t (.s3 x0 x1 x2) v) := rfl
theorem bw_s3 {x0} {x1} {x2} : bview (.o (.s3 x0 x1 x2)) = fview (.s3 x0 x1 x2) := rfl
theorem bo_s4 {x0} : bnext t (.o (.s4 x0)) v = .o (fnext t (.s4 x0) v) := rfl
theorem bw_s4 {x0} : bview (.o (.s4 x0)) = fview (.s4 x0) := rfl
theorem bo_s5 {x0} : bnext t (.o (.s5 x0)) v = .o (fnext t (.s5 x0) v) := rfl
theorem bw_s5 {x0} : bview (.o (.s5 x0)) = fview (.s5 x0) := rfl
theorem bo_s6 {x0} {x1} : bnext t (.o (.s6 x0 x1)) v = .o (fnext t (.s6 x0 x1) v) := rfl
theorem bw_s6 {x0} {x1} : bview (.o (.s6 x0 x1)) = fview (.s6 x0 x1) := rfl
theorem bo_s7 {x0} : bnext t (.o (.s7 x0)) v = .o (fnext t (.s7 x0) v) := rfl
theorem bw_s7 {x0} : bview (.o (.s7 x0)) = fview (.s7 x0) := rfl
theorem bo_s8 {x0} {x1} : bnext t (.o (.s8 x0 x1)) v = .o (fnext t (.s8 x0 x1) v) := rfl
theorem bw_s8 {x0} {x1} : bview (.o (.s8 x0 x1)) = fview (.s8 x0 x1) := rfl
theorem bo_c0 : bnext t (.o (.c0)) v = .o (fnext t (.c0) v) := rfl
theorem bw_c0 : bview (.o (.c0)) = fview (.c0) := rfl
theorem bo_c1 {x0} : bnext t (.o (.c1 x0)) v = .o (fnext t (.c1 x0) v) := rfl
theorem bw_c1 {x0} : bview (.o (.c1 x0)) = fview (.c1 x0) := rfl
theorem bo_c2 {x0} : bnext t (.o (.c2 x0)) v = .o (fnext t (.c2 x0) v) := rfl
theorem bw_c2 {x0} : bview (.o (.c2 x0)) = fview (.c2 x0) := rfl
theorem bo_c3 {x0} : bnext t (.o (.c3 x0)) v = .o (fnext t (.c3 x0) v) := rfl
theorem bw_c3 {x0} : bview (.o (.c3 x0)) = fview (.c3 x0) := rfl
theorem bo_c4 {x0} : bnext t (.o (.c4 x0)) v = .o (fnext t (.c4 x0) v) := rfl
theorem bw_c4 {x0} : bview (.o (.c4 x0)) = fview (.c4 x0) := rfl
theorem bo_c5 {x0} : bnext t (.o (.c5 x0)) v = .o (fnext t (.c5 x0) v) := rfl
theorem bw_c5 {x0} : bview (.o (.c5 x0)) = fview (.c5 x0) := rfl
theorem bo_c6 {x0} {x1} : bnext t (.o (.c6 x0 x1)) v = .o (fnext t (.c6 x0 x1) v) := rfl
theorem bw_c6 {x0} {x1} : bview (.o (.c6 x0 x1)) = fview (.c6 x0 x1) := rfl
theorem bo_r0 : bnext t (.o (.r0)) v = .o (fnext t (.r0) v) := rfl
theorem bw_r0 : bview (.o (.r0)) = fview (.r0) := rfl
theorem bo_r1 {x0} : bnext t (.o (.r1 x0)) v = .o (fnext t (.r1 x0) v) := rfl
theorem bw_r1 {x0} : bview (.o (.r1 x0)) = fview (.r1 x0) := rfl
theorem bo_r2 {x0} : bnext t (.o (.r2 x0)) v = .o (fnext t (.r2 x0) v) := rfl
theorem bw_r2 {x0} : bview (.o (.r2 x0)) = fview (.r2 x0) := rfl
theorem bo_r3 {x0} : bnext t (.o (.r3 x0)) v = .o (fnext t (.r3 x0) v) := rfl
theorem bw_r3 {x0} : bview (.o (.r3 x0)) = fview (.r3 x0) := rfl
theorem bo_r4 {x0} : bnext t (.o (.r4 x0)) v = .o (fnext t (.r4 x0) v) := rfl
theorem bw_r4 {x0} : bview (.o (.r4 x0)) = fview (.r4 x0) := rfl
theorem bo_r5 {x0} {x1} : bnext t (.o (.r5 x0 x1)) v = .o (fnext t (.r5 x0 x1) v) := rfl
theorem bw_r5 {x0} {x1} : bview (.o (.r5 x0 x1)) = fview (.r5 x0 x1) := rfl
theorem bo_r6 {x0} : bnext t (.o (.r6 x0)) v = .o (fnext t (.r6 x0) v) := rfl
theorem bw_r6 {x0} : bview (.o (.r6 x0)) = fview (.r6 x0) := rfl
theorem bo_r7 {x0} : bnext t (.o (.r7 x0)) v = .o (fnext t (.r7 x0) v) := rfl
theorem bw_r7 {x0} : bview (.o (.r7 x0)) = fview (.r7 x0) := rfl
theorem bo_r8 {x0} : bnext t (.o (.r8 x0)) v = .o (fnext t (.r8 x0) v) := rfl
theorem bw_r8 {x0} : bview (.o (.r8 x0)) = fview (.r8 x0) := rfl
theorem bo_r9 {x0} {x1} : bnext t (.o (.r9 x0 x1)) v = .o (fnext t (.r9 x0 x1) v) := rfl
theorem bw_r9 {x0} {x1} : bview (.o (.r9 x0 x1)) = fview (.r9 x0 x1) := rfl
theorem bo_r10 {x0} {x1} {x2} : bnext t (.o (.r10 x0 x1 x2)) v = .o (fnext t (.r10 x0 x1 x2) v) := rfl
theorem bw_r10 {x0} {x1} {x2} : bview (.o (.r10 x0 x1 x2)) = fview (.r10 x0 x1 x2) := rfl
theorem bo_g0 {x0} : bnext t (.o (.g0 x0)) v = .o (fnext t (.g0 x0) v) := rfl
theorem bw_g0 {x0} : bview (.o (.g0 x0)) = fview (.g0 x0) := rfl
theorem bo_g1 {x0} {x1} : bnext t (.o (.g1 x0 x1)) v = .o (fnext t (.g1 x0 x1) v) := rfl
theorem bw_g1 {x0} {x1} : bview (.o (.g1 x0 x1)) = fview (.g1 x0 x1) := rfl
theorem bo_g2 {x0} {x1} {x2} : bnext t (.o (.g2 x0 x1 x2)) v = .o (fnext t (.g2 x0 x1 x2) v) := rfl
theorem bw_g2 {x0} {x1} {x2} : bview (.o (.g2 x0 x1 x2)) = fview (.g2 x0 x1 x2) := rfl
theorem bo_g3 {x0} {x1} {x2} : bnext t (.o (.g3 x0 x1 x2)) v = .o (fnext t (.g3 x0 x1 x2) v) := rfl
theorem bw_g3 {x0} {x1} {x2} : bview (.o (.g3 x0 x1 x2)) = fview (.g3 x0 x1 x2) := rfl
theorem bo_g4 {x0} : bnext t (.o (.g4 x0)) v = .o (fnext t (.g4 x0) v) := rfl
theorem bw_g4 {x0} : bview (.o (.g4 x0)) = fview (.g4 x0) := rfl
theorem bo_g5 {x0} : bnext t (.o (.g5 x0)) v = .o (fnext t (.g5 x0) v) := rfl
theorem bw_g5 {x0} : bview (.o (.g5 x0)) = fview (.g5 x0) := rfl
theorem bo_g6 {x0} : bnext t (.o (.g6 x0)) v = .o (fnext t (.g6 x0) v) := rfl
theorem bw_g6 {x0} : bview (.o (.g6 x0)) = fview (.g6 x0) := rfl
theorem bo_g7 {x0} {x1} : bnext t (.o (.g7 x0 x1)) v = .o (fnext t (.g7 x0 x1) v) := rfl
theorem bw_g7 {x0} {x1} : bview (.o (.g7 x0 x1)) = fview (.g7 x0 x1) := rfl
theorem bo_g8 {x0} {x1} {x2} : bnext t (.o (.g8 x0 x1 x2)) v = .o (fnext t (.g8 x0 x1 x2) v) := rfl
theorem bw_g8 {x0} {x1} {x2} : bview (.o (.g8 x0 x1 x2)) = fview (.g8 x0 x1 x2) := rfl
theorem bo_x {x0} {x1} : bnext t (.o (.x x0 x1)) v = .o (fnext t (.x x0 x1) v) := rfl
theorem bw_x {x0} {x1} : bview (.o (.x x0 x1)) = fview (.x x0 x1) := rfl
theorem bo_xe {x0} {x1} : bnext t (.o (.xe x0 x1)) v = .o (fnext t (.xe x0 x1) v) := rfl
theorem bw_xe {x0} {x1} : bview (.o (.xe x0 x1)) = fview (.xe x0 x1) := rfl
theorem bo_xi {x0} {x1} : bnext t (.o (.xi x0 x1)) v = .o (fnext t (.xi x0 x1) v) := rfl
theorem bw_xi {x0} {x1} : bview (.o (.xi x0 x1)) = fview (.xi x0 x1) := rfl
theorem bo_done {o : Ans} : bnext t (.o (.done o)) v = .o (fnext t (.done o) v) := rfl
theorem bw_done {o : Ans} : bview (.o (.done o)) = fview (.done o) := rfl
theorem bn_o (h : isI p = false) : bnext t (.o p) v = .o (fnext t p v) := by cases p <;> first | rfl | cases h
theorem bv_o (h : isI p = false) : bview (.o p) = fview p := by cases p <;> first | rfl | cases h
theorem bn_i : bnext t (.o (.i r)) v = .q1 r v := rfl
theorem bv_i : bview (.o (.i r)) = .inl (.attr "_done_callbacks" selfV) := rfl
theorem bn_q1 : bnext t (.q1 r l) v = .q2 r v := rfl
theorem bv_q1 : bview (.q1 r l) = .inl (.call "iter(_)" [l]) := rfl
theorem bn_q2 : bnext t (.q2 r it) v = if v = noneV then .o (.done (.ok r)) else .q3 r it v := rfl
theorem bv_q2 : bview (.q2 r it) = .inl (.call "next(_)" [it]) := rfl
theorem bn_q3 : bnext t (.q3 r it c) v = match failed v with | some e => if isExcP "Exception" e = true then .q4 r it else .o (.done (.error e)) | none => .q2 r it := rfl
theorem bv_q3 : bview (.q3 r it c) = .inl (.call "_(_)" [c, selfV]) := rfl
theorem bn_q4 : bnext t (.q4 r it) v = .q2 r it := rfl
theorem bv_q4 : bview (.q4 r it) = .inl (.call "LOGGER.exception(_, _)" [logT, selfV]) := rfl
theorem bn_a0 : bnext t (.a0 i) v = .a1 i v := rfl
theorem bv_a0 : bview (.a0 i) = .inl (.attr "_condition" selfV) := rfl
theorem bn_a1 : bnext t (.a1 i k) v = .a2 i k := rfl
theorem bv_a1 : bview (.a1 i k) = .inl (.call "_.__enter__()" [k]) := rfl
theorem bn_a2 : bnext t (.a2 i k) v = if v = sC then .ay i k else if v = sN then .ay i k else if v = sF then .ay i k else .a3 i k := rfl
theorem bv_a2 : bview (.a2 i k) = .inl (.attr "_state" selfV) := rfl
theorem bn_a3 : bnext t (.a3 i k) v = .a4 i k v := rfl
theorem bv_a3 : bview (.a3 i k) = .inl (.attr "_done_callbacks" selfV) := rfl
theorem bn_a4 : bnext t (.a4 i k l) v = .ax i k := rfl
theorem bv_a4 : bview (.a4 i k l) = .inl (.call "_.append(_)" [l, cbV i]) := rfl
theorem bn_ax : bnext t (.ax i k) v = .o (.done (.ok noneV)) := rfl
theorem bv_ax : bview (.ax i k) = .inl (.call "_.__exit__(_)" [k, noneV]) := rfl
theorem bn_ay : bnext t (.ay i k) v = .a5 i := rfl
theorem bv_ay : bview (.ay i k) = .inl (.call "_.__exit__(_)" [k, noneV]) := rfl
theorem bn_a5 : bnext t (.a5 i) v = match failed v with | some e => if isExcP "Exception" e = true then .a6 i else .o (.done (.error e)) | none => .o (.done (.ok noneV)) := rfl
theorem bv_a5 : bview (.a5 i) = .inl (.call "_(_)" [cbV i, selfV]) := rfl
theorem bn_a6 : bnext t (.a6 i) v = .o (.done (.ok noneV)) := rfl
theorem bv_a6 : bview (.a6 i) = .inl (.call "LOGGER.exception(_, _)" [logT, selfV]) := rfl
end
set_option maxHeartbeats 2000000 in
/-- `_invoke_callbacks` from its first step on -/
theorem tail {t n : Nat} {r : V} (h : List V) {x : Req ⊕ Ans} (lt : h.length < n) (hx : bview (h.foldl (bnext t) (.o (.i r))) = x) :
    Tries (futureInvokeCallbacks (BI t) n selfV ⟨h.map .ok, none⟩) (fun _ u => ends (.ok r) u = x) fun e u => ends (.error e) u = x := by
  unfold futureInvokeCallbacks
  far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq]
  revert hx lt; revert h
  refine all_h ?_ ?_
  · intro _ hx; simp only [List.map_nil, List.foldl_nil] at hx ⊢; far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx ⊢; exact hx
  intro l h lt hx; far [PyLean.TextLibs.Op.Over, stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx ⊢
  revert hx lt; revert h
  refine all_h ?_ ?_
  · intro _ hx; far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx ⊢; exact hx
  intro it h lt hx; far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx ⊢
  replace lt : h.length < n := by simp only [List.length_cons] at lt; omega
  unfold For; far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq]
  induction n generalizing h x with
  | zero => omega
  | succ n ih =>
    rw [While.eq_2]
    revert hx; revert lt; revert h; refine all_h ?_ ?_
    · intro lt hx; far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx ⊢; exact hx
    · intro v h lt hx; far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx ⊢
      try simp only [List.length_cons] at lt
      split <;> (rename_i hq; simp only [hq, ite_true, ite_false] at hx)
      · (try far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx); exact hx
      try far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx
      revert hx; revert lt; revert h; refine all_h ?_ ?_
      · intro lt hx; far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx ⊢; exact hx
      intro w h lt hx; far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx ⊢
      try simp only [List.length_cons] at lt
      split <;> (rename_i hq; try simp only [hq] at hx)
      · split <;> (rename_i hq; simp only [hq, ite_true, ite_false] at hx)
        · revert hx; revert lt; revert h; refine all_h ?_ ?_
          · intro lt hx; far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx ⊢; exact hx
          · intro w h lt hx; far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx ⊢; exact ih _ hx (by simp only [List.length_cons] at lt; omega)
        · (try far [stopE, bi_attr, bi_none, bi_s, bi_run, bi_call, bi_next, bi_isExc, logT, noneV, fview.eq_42, bdone, bw_done, bn_i, bv_i, bn_q1, bv_q1, bn_q2, bv_q2, bn_q3, bv_q3, bn_q4, bv_q4, bn_a0, bv_a0, bn_a1, bv_a1, bn_a2, bv_a2, bn_a3, bv_a3, bn_a4, bv_a4, bn_ax, bv_ax, bn_ay, bv_ay, bn_a5, bv_a5, bn_a6, bv_a6, ne_eq] at hx); exact hx
      · exact ih _ hx (by omega)
end PyLean.CoreLibs.FutMod
